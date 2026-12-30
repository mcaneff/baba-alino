// Baba Alino explorer: the static page's logic. Plain JavaScript, no libraries.
//
// It reads only files under data/ (written by scripts/build_site.py, described in
// data/README.md). Every picture there is already on the web map grid, so one pixel
// coordinate system serves the photos, the model maps and the shapes: x from 0 to W
// (west to east), y from 0 to H (north to south). Shapes come as longitude/latitude
// and are converted to that grid here.

const AREA_ID = "chayka"; // which area of data/manifest.json this page shows
const DATA = "data/";
const PLAY_MS = 160; // one picture per this many milliseconds when playing
const CHART_WIDTH = 1000; // chart drawing units across the whole period; x is to scale by date
const DAY_MS = 86400000;
const MAX_ZOOM = 4;
const ZOOM_STEP = 1.6;
const SCALE_BAR_M = 200;
const CAUSE_ORDER = ["Thinning", "Salvage", "Clear Cut", "Biotic", "Wind", "Wildfire"]; // the logging causes first
const CAUSES_ON_AT_START = ["Thinning", "Salvage"]; // the owner's choice: the page opens on these two
// The model colour ramp (matplotlib "inferno", 8 stops), and grey for pixels the model does not score.
const RAMP = [[0, 0, 4], [40, 11, 84], [101, 21, 110], [159, 42, 99], [212, 72, 66], [245, 125, 21], [250, 193, 39], [252, 255, 164]];
const NOT_SCORED_GREY = [58, 65, 76];
const EARTH_RADIUS_M = 6378137; // Web Mercator sphere

const state = {
  lang: "bg",
  frame: 0, // index into frames: the clear picture shown
  pick: null, // selected patch number
  off: new Set(CAUSE_ORDER.filter((c) => !CAUSES_ON_AT_START.includes(c))), // causes switched off
  compare: false,
  cut: 50, // compare slider, % of the frame width
  edge: true,
  owners: false, // the Forest Agency's ownership areas over the photo
  ownerOff: new Set(), // owner categories hidden
  ownerOpacity: 0.35, // fill opacity of the ownership areas, 0-1
  pixel: null, // {x, y} grid pixel whose history is drawn at the bottom
  imagery: "sentinel", // the satellite panel's pictures: "sentinel" (every picture, 10 m) or "hires" (Esri Wayback)
  hiresBefore: 0, // index into wayback.captures: the "before" side of the comparison
  hiresAfter: 0, // and the picture shown
  zoom: 1,
  cx: 0, // centre of the view, grid pixels
  cy: 0,
  playing: false,
  hover: null, // {x, y} grid pixel under the pointer
  ready: false, // model maps loaded
};

let manifest, area, frames, summers, summary, patches, alertRows, forestPath, ownership;
let frameTimes; // each frame's date, milliseconds since 1970
let alertsByPixel = new Map(); // "x,y" -> that pixel's agreed alerts
let wayback = null; // {credit, tile_url, captures} when the area has Esri Wayback captures
const drawnTiles = { "hires-now": "", "hires-before": "" }; // which tiles each layer holds now
const WORLD_M = 2 * Math.PI * EARTH_RADIUS_M; // Web Mercator world width, metres
const TILE_PX = 256;
const MAX_TILE_ZOOM = 19;
let W, H; // web grid size, pixels
let metresPerPixel; // on the ground, at the area's centre
let atlases = {}; // cause -> {values: Uint8Array, width}
let newPerFrame = {}; // cause -> pixels newly alerted at each frame (since the previous one)
let timer = null;
let grab = null; // pointer drag in progress

// ---------- small helpers ----------

const $ = (id) => document.getElementById(id);
const t = () => STRINGS[state.lang];
const causesOn = () => CAUSE_ORDER.filter((c) => !state.off.has(c));

function el(tag, attributes = {}, children = []) {
  const node = document.createElement(tag);
  for (const [name, value] of Object.entries(attributes)) {
    if (name === "text") node.textContent = value;
    else node.setAttribute(name, value);
  }
  for (const child of children) node.append(child);
  return node;
}

function svgEl(tag, attributes = {}) {
  const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [name, value] of Object.entries(attributes)) node.setAttribute(name, value);
  return node;
}

function fill(template, values) {
  return template.replace(/\{(\w+)\}/g, (_, name) => values[name]);
}

function formatNumber(value, digits) {
  const text = value.toFixed(digits);
  return state.lang === "bg" ? text.replace(".", ",") : text;
}

function formatHa(hectares) {
  return formatNumber(hectares, 2) + t().ha;
}

function formatDay(isoDate) {
  const [year, month, day] = isoDate.split("-").map(Number);
  return day + " " + t().months[month - 1] + " " + year + t().year;
}

function frameLabel(index) {
  return formatDay(frames[index].date);
}

function monthName(yearMonth) {
  const [year, month] = yearMonth.split("-").map(Number);
  const name = t().months[month - 1];
  return name[0].toUpperCase() + name.slice(1) + " " + year;
}

function causeName(cause) {
  return manifest.causes[cause][state.lang];
}

// ---------- loading ----------

async function loadJson(path) {
  const response = await fetch(DATA + path);
  if (!response.ok) throw new Error(path + ": " + response.status);
  return response.json();
}

// A cause atlas holds every frame's map of one cause, tiled; the grey value of each pixel is the
// probability in whole percent (0-100), or not_scored. Read as raw bytes, without colour management.
async function loadAtlas(path) {
  const blob = await (await fetch(DATA + path)).blob();
  const bitmap = await createImageBitmap(blob, { colorSpaceConversion: "none", premultiplyAlpha: "none" });
  const canvas = document.createElement("canvas");
  canvas.width = bitmap.width;
  canvas.height = bitmap.height;
  const context = canvas.getContext("2d", { willReadFrequently: true });
  context.drawImage(bitmap, 0, 0);
  const rgba = context.getImageData(0, 0, bitmap.width, bitmap.height).data;
  const values = new Uint8Array(bitmap.width * bitmap.height);
  for (let i = 0; i < values.length; i++) values[i] = rgba[i * 4];
  return { values: values, width: bitmap.width };
}

async function start() {
  manifest = await loadJson("manifest.json");
  area = manifest.areas.find((a) => a.id === AREA_ID);
  const folder = area.folder + "/";
  [W, H] = area.image_size_px;
  const [patchData, pixelData, forestData, ownershipData] = await Promise.all([
    loadJson(folder + "patches.geojson"),
    loadJson(folder + "pixel_alerts.json"),
    loadJson(folder + area.forest_outline),
    loadJson(folder + area.ownership),
  ]);
  ownership = ownershipData.features;
  if (area.wayback) {
    wayback = await loadJson(folder + area.wayback);
    state.hiresBefore = 0;
    state.hiresAfter = wayback.captures.length - 1;
  }
  [frames, summers, summary] = await Promise.all([
    loadJson(folder + area.frames),
    loadJson(folder + "summers.json"),
    loadJson(folder + "summary.json"),
  ]);
  frameTimes = frames.map((f) => Date.parse(f.date));
  metresPerPixel = groundMetresPerPixel();
  alertRows = pixelData.rows.map((row) => rowObject(pixelData.columns, row));
  patches = patchData.features.map(patchFromFeature);
  forestPath = geometryToPath(forestData.features[0].geometry);
  newPerFrame = countNewAlerts();
  for (const row of alertRows) {
    const [x, y] = toPixel(row.lon, row.lat).map(Math.floor);
    const key = x + "," + y;
    if (!alertsByPixel.has(key)) alertsByPixel.set(key, []);
    alertsByPixel.get(key).push(row);
  }

  state.lang = savedLanguage();
  const opening = openingPatch();
  state.pick = opening.patch;
  state.frame = opening.firstFrame;
  state.cx = (opening.box[0] + opening.box[2]) / 2;
  state.cy = (opening.box[1] + opening.box[3]) / 2;
  const [firstX, firstY] = opening.pixelsOnGrid[0] || [Math.floor(state.cx), Math.floor(state.cy)];
  state.pixel = { x: firstX, y: firstY };

  buildStaticParts();
  render();
  preloadPhotos();
  await loadAtlases();
}

async function loadAtlases() {
  const spec = area.cause_atlas;
  const loaded = await Promise.all(CAUSE_ORDER.map((c) => loadAtlas(area.folder + "/" + spec.files[c])));
  CAUSE_ORDER.forEach((cause, i) => (atlases[cause] = loaded[i]));
  state.ready = true;
  render();
}

// So playing through the pictures does not wait for each one.
function preloadPhotos() {
  for (const frame of frames) new Image().src = DATA + area.folder + "/" + frame.image;
}

function rowObject(columns, row) {
  const item = {};
  columns.forEach((name, i) => (item[name] = row[i]));
  return item;
}

function savedLanguage() {
  try {
    const saved = localStorage.getItem("forestwatch-lang");
    if (saved === "bg" || saved === "en") return saved;
  } catch (error) {
    // Storage blocked (private mode): Bulgarian, the default.
  }
  return "bg";
}

// ---------- geometry: longitude/latitude to the web grid ----------

function mercator(lon, lat) {
  const x = EARTH_RADIUS_M * (lon * Math.PI) / 180;
  const y = EARTH_RADIUS_M * Math.log(Math.tan(Math.PI / 4 + (lat * Math.PI) / 360));
  return [x, y];
}

function toPixel(lon, lat) {
  const [west, south, east, north] = area.image_bounds;
  const [left, bottom] = mercator(west, south);
  const [right, top] = mercator(east, north);
  const [x, y] = mercator(lon, lat);
  return [((x - left) / (right - left)) * W, ((top - y) / (top - bottom)) * H];
}

// The longitude and latitude of a grid position: the reverse of toPixel.
function fromPixel(x, y) {
  const [west, south, east, north] = area.image_bounds;
  const [left, bottom] = mercator(west, south);
  const [right, top] = mercator(east, north);
  const mx = left + (x / W) * (right - left);
  const my = top - (y / H) * (top - bottom);
  const lon = (mx / EARTH_RADIUS_M) * (180 / Math.PI);
  const lat = (2 * Math.atan(Math.exp(my / EARTH_RADIUS_M)) - Math.PI / 2) * (180 / Math.PI);
  return [lon, lat];
}

function groundMetresPerPixel() {
  const [west, south, east, north] = area.image_bounds;
  const widthM = mercator(east, south)[0] - mercator(west, south)[0];
  const latitude = ((south + north) / 2) * (Math.PI / 180);
  return (widthM / W) * Math.cos(latitude); // Web Mercator stretches distances by 1 / cos(latitude)
}

function ringToPath(ring) {
  return ring.map(([lon, lat], i) => {
    const [x, y] = toPixel(lon, lat);
    return (i ? "L" : "M") + x.toFixed(2) + " " + y.toFixed(2);
  }).join("") + "Z";
}

function geometryToPath(geometry) {
  const polygons = geometry.type === "Polygon" ? [geometry.coordinates] : geometry.coordinates;
  return polygons.map((rings) => rings.map(ringToPath).join("")).join("");
}

function geometryBox(geometry) {
  const polygons = geometry.type === "Polygon" ? [geometry.coordinates] : geometry.coordinates;
  const points = polygons.flat(2).map(([lon, lat]) => toPixel(lon, lat));
  const xs = points.map((p) => p[0]);
  const ys = points.map((p) => p[1]);
  return [Math.min(...xs), Math.min(...ys), Math.max(...xs), Math.max(...ys)];
}

// ---------- patches and alerts ----------

// The first frame on or after a date: where something that happened that day first shows.
function frameIndexOf(isoDate) {
  const index = frames.findIndex((f) => f.date >= isoDate.slice(0, 10));
  return index < 0 ? frames.length - 1 : index;
}

// Where a frame sits on the time charts, in CHART_WIDTH units, to scale by date.
function frameX(index) {
  return timeX(frameTimes[index]);
}

function timeX(milliseconds) {
  const first = frameTimes[0];
  const last = frameTimes[frameTimes.length - 1];
  return ((milliseconds - first) / (last - first)) * CHART_WIDTH;
}

// The frame closest in time to a point on a chart (0 = left edge, 1 = right edge).
function frameNearest(share) {
  const x = share * CHART_WIDTH;
  let best = 0;
  frameTimes.forEach((_, i) => {
    if (Math.abs(frameX(i) - x) < Math.abs(frameX(best) - x)) best = i;
  });
  return best;
}

function patchFromFeature(feature) {
  const p = feature.properties;
  const pixels = alertRows.filter((row) => row.patch === p.patch).map((row) => {
    const [x, y] = toPixel(row.lon, row.lat);
    return [Math.floor(x), Math.floor(y)];
  });
  return {
    ...p,
    path: geometryToPath(feature.geometry),
    box: geometryBox(feature.geometry),
    firstFrame: frameIndexOf(p.first_date),
    pixelsOnGrid: pixels,
  };
}

function largestPatch(candidates) {
  return candidates.reduce((best, p) => (p.area_ha > best.area_ha ? p : best), candidates[0]);
}

// The page opens on what the story is about: the largest change in private forest where the plan
// foresees no felling; failing that, the largest change where no felling is planned; failing that, any.
function openingPatch() {
  const shown = patches.filter((p) => !state.off.has(p.cause));
  const candidates = shown.length ? shown : patches;
  const unplanned = candidates.filter((p) => p.planned_felling === false);
  const privateUnplanned = unplanned.filter((p) => p.owner_en === "private");
  return largestPatch(privateUnplanned.length ? privateUnplanned : unplanned.length ? unplanned : candidates);
}

// Pixels newly alerted at each frame, per cause.
function countNewAlerts() {
  const counts = {};
  for (const cause of CAUSE_ORDER) counts[cause] = new Array(frames.length).fill(0);
  for (const row of alertRows) counts[row.cause][frameIndexOf(row.date)] += 1;
  return counts;
}

// ---------- model values ----------

// One cause's probability (whole percent) at a grid pixel as of a frame, or null where not scored.
function valueAt(cause, frame, x, y) {
  const spec = area.cause_atlas;
  const atlas = atlases[cause];
  const row = Math.floor(frame / spec.columns);
  const column = frame % spec.columns;
  const value = atlas.values[(row * H + y) * atlas.width + column * W + x];
  return value === spec.not_scored ? null : value;
}

// The selected causes added up (capped at 100), or -1 where the model does not score the pixel.
function chanceAt(frame, x, y, causes) {
  let sum = 0;
  for (const cause of causes) {
    const value = valueAt(cause, frame, x, y);
    if (value === null) return -1;
    sum += value;
  }
  return Math.min(100, sum);
}

// ---------- the view frame (zoom and pan) ----------

function frame() {
  const w = W / state.zoom;
  const h = H / state.zoom;
  return {
    w: w,
    h: h,
    x: Math.min(W - w, Math.max(0, state.cx - w / 2)),
    y: Math.min(H - h, Math.max(0, state.cy - h / 2)),
  };
}

function zoomBy(factor) {
  const view = frame();
  state.zoom = Math.min(MAX_ZOOM, Math.max(1, state.zoom * factor));
  state.cx = view.x + view.w / 2;
  state.cy = view.y + view.h / 2;
  render();
}

function gridPointAt(event, bounds, view) {
  return [
    view.x + ((event.clientX - bounds.left) / bounds.width) * view.w,
    view.y + ((event.clientY - bounds.top) / bounds.height) * view.h,
  ];
}

// ---------- drawing ----------

function buildStaticParts() {
  for (const frameEl of [$("photo-frame"), $("model-frame")]) frameEl.style.aspectRatio = W + " / " + H;
  $("model-canvas").width = W;
  $("model-canvas").height = H;
  for (const id of ["photo-now", "photo-before"]) {
    $(id).setAttribute("width", W);
    $(id).setAttribute("height", H);
  }
  $("before-rect").setAttribute("height", H);
  $("month").max = frames.length - 1;
  for (const svg of [$("bars"), ...document.querySelectorAll(".chart-box svg")]) {
    svg.setAttribute("viewBox", "0 0 " + CHART_WIDTH + " 100");
  }
  for (const cause of CAUSE_ORDER) {
    const colour = CAUSE_COLOURS[cause];
    $("patch-layers").append(svgEl("path", {
      "data-cause": cause, fill: colour, "fill-opacity": 0.38, stroke: colour, "stroke-width": 1.4, "vector-effect": "non-scaling-stroke",
    }));
    $("bars").append(svgEl("path", { fill: colour }));
  }
  for (const feature of ownership) {
    const colour = OWNER_COLOURS[feature.properties.owner_en] || OTHER_OWNER_COLOUR;
    $("owner-layers").append(svgEl("path", {
      d: geometryToPath(feature.geometry), fill: colour, stroke: colour, "stroke-width": 1.6,
      "vector-effect": "non-scaling-stroke", "data-owner": feature.properties.owner_en,
    }));
  }
  // Outlines keep the same width on screen at every zoom.
  for (const path of document.querySelectorAll(".edge, .pick, .spot, .chosen")) path.setAttribute("vector-effect", "non-scaling-stroke");
  buildPixelChart();
  drawYearMarks("year-lines", "year-labels");
  drawYearMarks("pixel-year-lines", "pixel-year-labels");
  bindEvents();
}

function drawYearMarks(linesId, labelsId) {
  $(linesId).replaceChildren();
  $(labelsId).replaceChildren();
  const firstYear = new Date(frameTimes[0]).getUTCFullYear() + 1;
  const lastYear = new Date(frameTimes[frameTimes.length - 1]).getUTCFullYear();
  for (let year = firstYear; year <= lastYear; year++) {
    const left = (timeX(Date.UTC(year, 0, 1)) / CHART_WIDTH) * 100 + "%";
    const line = el("div");
    line.style.left = left;
    $(linesId).append(line);
    const label = el("span", { text: String(year) });
    label.style.left = left;
    $(labelsId).append(label);
  }
}

// The pixel chart: one line per cause switched on, a thicker line for those causes together, dashes for
// their alerts. Causes switched off are left out, as on the model map.
function buildPixelChart() {
  const svg = $("pixel-svg");
  svg.setAttribute("viewBox", "0 0 " + CHART_WIDTH + " 100");
  svg.append(svgEl("path", { d: "M0 50H" + CHART_WIDTH, stroke: "#C5CFC9", "stroke-dasharray": "4 4", "vector-effect": "non-scaling-stroke" }));
  svg.append(svgEl("g", { id: "pixel-alert-lines" }));
  for (const cause of CAUSE_ORDER) {
    svg.append(svgEl("path", {
      "data-cause": cause, fill: "none", stroke: CAUSE_COLOURS[cause], "stroke-width": 1.8, "vector-effect": "non-scaling-stroke",
    }));
  }
  svg.append(svgEl("path", { id: "pixel-total", fill: "none", stroke: "#14231B", "stroke-width": 2.6, "vector-effect": "non-scaling-stroke" }));
}

function render() {
  renderText();
  renderToolbar();
  renderMaps();
  renderModel();
  renderCharts();
  renderSide();
  renderStory();
  renderPixel();
}

function renderText() {
  const words = t();
  document.documentElement.lang = state.lang;
  document.title = words.pageTitle;
  for (const node of document.querySelectorAll("[data-text]")) node.textContent = words[node.dataset.text];
  for (const button of document.querySelectorAll("[data-lang]")) {
    button.setAttribute("aria-pressed", String(button.dataset.lang === state.lang));
  }
  for (const button of document.querySelectorAll("[data-zoom]")) {
    button.setAttribute("aria-label", button.dataset.zoom === "in" ? words.zoomIn : words.zoomOut);
  }
  $("cut").setAttribute("aria-label", words.cut);
  $("month").setAttribute("aria-label", words.month);
  $("causes-group").setAttribute("aria-label", words.outputs);
  $("map-section").setAttribute("aria-label", words.map);
  $("time-section").setAttribute("aria-label", words.time);
  $("side").setAttribute("aria-label", words.changes);
  $("scale").firstElementChild.textContent = SCALE_BAR_M + (state.lang === "bg" ? " м" : " m");
  renderOwnerLegend();
  const credits = $("credits");
  credits.replaceChildren(el("strong", { text: "Forest Watch" }), ...manifest.credits.map((c) => el("span", { text: c[state.lang] })));
}

function ownerName(ownerEn, ownerBg) {
  return t().owners[ownerEn] || (state.lang === "bg" ? ownerBg : ownerEn) || t().noData;
}

// Each owner is a button: pressed shows its land on the map.
function renderOwnerLegend() {
  $("owner-legend").setAttribute("aria-label", t().ownership);
  $("owner-legend").replaceChildren(...ownership.map((feature) => {
    const owner = feature.properties.owner_en;
    const shown = !state.ownerOff.has(owner);
    const colour = OWNER_COLOURS[owner] || OTHER_OWNER_COLOUR;
    const swatch = el("i");
    swatch.style.borderColor = colour;
    swatch.style.background = shown ? colour : "transparent";
    const name = ownerName(owner, feature.properties.owner_bg);
    const button = el("button", { type: "button", class: "owner", "aria-pressed": String(shown) }, [swatch, name + ", " + formatHa(feature.properties.area_ha)]);
    button.addEventListener("click", () => toggleOwner(owner));
    return button;
  }));
}

function renderToolbar() {
  const words = t();
  $("month-name").textContent = frameLabel(state.frame);
  $("play").classList.toggle("playing", state.playing);
  $("play").setAttribute("aria-label", state.playing ? words.stop : words.play);
  $("previous").setAttribute("aria-label", words.previous);
  $("next").setAttribute("aria-label", words.next);
  $("previous").disabled = state.frame === 0;
  $("next").disabled = state.frame === frames.length - 1;
  $("compare").setAttribute("aria-pressed", String(state.compare));
  $("cause-buttons").replaceChildren(...CAUSE_ORDER.map((cause) => {
    const on = !state.off.has(cause);
    const box = el("span", { class: "box" });
    box.style.borderColor = CAUSE_COLOURS[cause];
    box.style.background = on ? CAUSE_COLOURS[cause] : "transparent";
    const button = el("button", { type: "button", class: "cause", "aria-pressed": String(on) }, [box, causeName(cause)]);
    button.addEventListener("click", () => toggleCause(cause));
    return button;
  }));
  renderImageryControls();
  $("edge-on").checked = state.edge;
  $("owners-on").checked = state.owners;
  $("owner-controls").hidden = !state.owners;
  $("owner-opacity").value = Math.round(state.ownerOpacity * 100);
}

function renderImageryControls() {
  const words = t();
  if (!wayback) return;
  const choices = [["sentinel", words.imagerySentinel], ["hires", words.imageryHires]];
  $("imagery").setAttribute("aria-label", words.photo);
  $("imagery").replaceChildren(...choices.map(([id, name]) => {
    const button = el("button", { type: "button", "aria-pressed": String(state.imagery === id), text: name });
    button.addEventListener("click", () => setImagery(id));
    return button;
  }));
  $("hires-pick").hidden = state.imagery !== "hires";
  for (const [id, chosen] of [["hires-before", state.hiresBefore], ["hires-after", state.hiresAfter]]) {
    $(id).replaceChildren(...wayback.captures.map((capture, i) => {
      const option = el("option", { value: String(i), text: formatDay(capture.captured) + " · " + formatNumber(capture.resolution_m, 2) + (state.lang === "bg" ? " м" : " m") });
      if (i === chosen) option.selected = true;
      return option;
    }));
  }
}

function photoFor(index) {
  return frames[index];
}

function renderMaps() {
  const words = t();
  const view = frame();
  const viewBox = [view.x, view.y, view.w, view.h].join(" ");
  const current = photoFor(state.frame);
  const before = summers.find((s) => s.year === 2019) || summers[0];
  const comparing = state.compare;

  $("photo-svg").setAttribute("viewBox", viewBox);
  $("model-svg").setAttribute("viewBox", viewBox);
  $("photo-svg").setAttribute("aria-label", words.mapAlt + frameLabel(state.frame));
  $("model-svg").setAttribute("aria-label", words.modelAlt + frameLabel(state.frame));
  const hires = wayback && state.imagery === "hires";
  $("photo-now").style.display = hires ? "none" : "";
  $("photo-before").style.display = hires ? "none" : "";
  $("photo-now").setAttribute("href", current ? DATA + area.folder + "/" + current.image : "");
  $("shot").textContent = current ? formatDay(current.date) : words.noData;
  renderTiles("hires-now", hires ? wayback.captures[state.hiresAfter] : null, view);
  renderTiles("hires-before", hires && comparing ? wayback.captures[state.hiresBefore] : null, view);
  $("hires-credit").hidden = !hires;
  if (hires) {
    const after = wayback.captures[state.hiresAfter];
    $("shot").textContent = fill(words.hiresShot, { date: formatDay(after.captured), provider: after.provider, res: formatNumber(after.resolution_m, 2) });
    $("hires-credit").textContent = wayback.credit;
  }

  $("photo-before").setAttribute("href", DATA + area.folder + "/" + before.image);
  $("before-rect").setAttribute("width", comparing ? view.x + (state.cut / 100) * view.w : 0);
  $("compare-overlay").hidden = !comparing;
  for (const node of [$("compare-overlay").querySelector(".cut-line"), $("compare-overlay").querySelector(".cut-knob")]) {
    node.style.left = state.cut + "%";
  }
  $("cut").value = state.cut;
  $("shot-before").textContent = hires ? formatDay(wayback.captures[state.hiresBefore].captured) : formatDay(before.image_date);
  $("shot-after").textContent = hires ? formatDay(wayback.captures[state.hiresAfter].captured) : current ? formatDay(current.date) : "";

  const pick = patches.find((p) => p.patch === state.pick);
  const pickVisible = pick && pick.firstFrame <= state.frame && !state.off.has(pick.cause);
  $("owner-layers").style.display = state.owners ? "" : "none";
  for (const path of $("owner-layers").children) {
    path.style.display = state.ownerOff.has(path.dataset.owner) ? "none" : "";
    path.setAttribute("fill-opacity", state.ownerOpacity);
    path.setAttribute("stroke-opacity", Math.min(1, state.ownerOpacity + 0.4));
  }
  for (const path of document.querySelectorAll(".chosen")) {
    path.setAttribute("d", state.pixel ? `M${state.pixel.x} ${state.pixel.y}h1v1h-1Z` : "M0 0");
    path.setAttribute("stroke", "#FFD21A");
    path.setAttribute("stroke-width", 2.4);
  }
  for (const path of document.querySelectorAll(".edge")) path.setAttribute("d", state.edge ? forestPath : "M0 0");
  for (const path of document.querySelectorAll(".pick")) {
    path.setAttribute("d", pickVisible ? pick.path : "M0 0");
    path.setAttribute("stroke-width", 2.6);
  }
  for (const path of document.querySelectorAll(".spot")) {
    path.setAttribute("d", state.hover ? `M${state.hover.x} ${state.hover.y}h1v1h-1Z` : "M0 0");
    path.setAttribute("stroke-width", 1.2);
  }
  for (const path of $("patch-layers").children) {
    const cause = path.dataset.cause;
    const shown = state.off.has(cause) ? [] : patches.filter((p) => p.cause === cause && p.firstFrame <= state.frame);
    path.setAttribute("d", shown.map((p) => p.path).join("") || "M0 0");
    // With ownership shown, colour means owner: changes become white outlines.
    path.setAttribute("stroke", state.owners ? "#FFFFFF" : CAUSE_COLOURS[cause]);
    path.setAttribute("fill-opacity", state.owners ? 0 : 0.38);
  }
  for (const svg of [$("photo-svg"), $("model-svg")]) svg.style.touchAction = state.zoom > 1 ? "none" : "pan-y";

  const canvas = $("model-canvas");
  canvas.style.left = (-view.x / view.w) * 100 + "%";
  canvas.style.top = (-view.y / view.h) * 100 + "%";
  canvas.style.width = state.zoom * 100 + "%";
  canvas.style.height = state.zoom * 100 + "%";
  $("scale").style.width = (SCALE_BAR_M / metresPerPixel / view.w) * 100 + "%";
  renderReadout();
}

// ---------- Esri Wayback tiles ----------
// The web grid is Web Mercator, like the tiles, so a tile is a plain rectangle on it.

function gridToMercator(x, y) {
  const [west, south, east, north] = area.image_bounds;
  const [left, bottom] = mercator(west, south);
  const [right, top] = mercator(east, north);
  return [left + (x / W) * (right - left), top - (y / H) * (top - bottom)];
}

function mercatorToGrid(mx, my) {
  const [west, south, east, north] = area.image_bounds;
  const [left, bottom] = mercator(west, south);
  const [right, top] = mercator(east, north);
  return [((mx - left) / (right - left)) * W, ((top - my) / (top - bottom)) * H];
}

// The tile zoom whose pixels are about as fine as the screen shows: sharper only costs downloads.
function tileZoom(view) {
  const screenPx = $("photo-frame").clientWidth * (window.devicePixelRatio || 1);
  const wantedMetresPerPx = (view.w * metresPerPixel) / Math.max(1, screenPx);
  const groundPerMercator = metresPerPixel / ((gridToMercator(1, 0)[0] - gridToMercator(0, 0)[0]) || 1);
  let zoom = 10;
  while (zoom < MAX_TILE_ZOOM && (WORLD_M / TILE_PX / 2 ** zoom) * groundPerMercator > wantedMetresPerPx) zoom++;
  return zoom;
}

function renderTiles(layerId, capture, view) {
  const layer = $(layerId);
  if (!capture) {
    if (drawnTiles[layerId]) layer.replaceChildren();
    drawnTiles[layerId] = "";
    return;
  }
  const zoom = tileZoom(view);
  const tileM = WORLD_M / 2 ** zoom;
  const [left, top] = gridToMercator(view.x, view.y);
  const [right, bottom] = gridToMercator(view.x + view.w, view.y + view.h);
  const columns = [Math.floor((left + WORLD_M / 2) / tileM), Math.floor((right + WORLD_M / 2) / tileM)];
  const rows = [Math.floor((WORLD_M / 2 - top) / tileM), Math.floor((WORLD_M / 2 - bottom) / tileM)];
  const key = [capture.release, zoom, ...columns, ...rows].join("/");
  if (key === drawnTiles[layerId]) return; // the same tiles are already there
  drawnTiles[layerId] = key;
  const images = [];
  for (let row = rows[0]; row <= rows[1]; row++) {
    for (let column = columns[0]; column <= columns[1]; column++) {
      const [x, y] = mercatorToGrid(column * tileM - WORLD_M / 2, WORLD_M / 2 - row * tileM);
      const [x2] = mercatorToGrid((column + 1) * tileM - WORLD_M / 2, 0);
      const size = x2 - x;
      const url = wayback.tile_url.replace("{release}", capture.release).replace("{z}", zoom).replace("{y}", row).replace("{x}", column);
      images.push(svgEl("image", { href: url, x: x, y: y, width: size * 1.002, height: size * 1.002, preserveAspectRatio: "none" }));
    }
  }
  layer.replaceChildren(...images);
}

function renderReadout() {
  const words = t();
  const causes = causesOn();
  let text = "";
  if (!causes.length) text = words.off;
  else if (!state.ready) text = words.loading;
  else if (state.hover) {
    const chance = chanceAt(state.frame, state.hover.x, state.hover.y, causes);
    text = chance < 0 ? words.outside : words.under + chance + " %";
  }
  $("readout").textContent = text;
}

let drawnModel = ""; // what the canvas shows now, so it is redrawn only when that changes

function renderModel() {
  if (!state.ready) return;
  const causes = causesOn();
  const stamp = state.frame + "|" + causes.join(",");
  if (stamp === drawnModel) return;
  drawnModel = stamp;
  const context = $("model-canvas").getContext("2d");
  const image = context.createImageData(W, H);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const chance = causes.length ? chanceAt(state.frame, x, y, causes) : chanceAt(state.frame, x, y, CAUSE_ORDER) < 0 ? -1 : 0;
      const colour = chance < 0 ? NOT_SCORED_GREY : rampColour(chance / 100);
      const at = (y * W + x) * 4;
      image.data.set(colour, at);
      image.data[at + 3] = 255;
    }
  }
  context.putImageData(image, 0, 0);
}

function rampColour(share) {
  const position = share * (RAMP.length - 1);
  const low = Math.min(RAMP.length - 2, Math.floor(position));
  const part = position - low;
  return RAMP[low].map((value, band) => Math.round(value + (RAMP[low + 1][band] - value) * part));
}

function renderCharts() {
  const causes = causesOn();
  // Scaled to the causes switched on, so a few selected causes still fill the chart.
  const totals = frames.map((_, i) => causes.reduce((sum, c) => sum + newPerFrame[c][i], 0));
  const scaleNew = Math.max(1, ...totals);
  const scaleSum = Math.max(1, totals.reduce((a, b) => a + b, 0));
  // At least 3 screen pixels wide and 3 % tall, so small changes do not vanish on a narrow screen.
  const chartPx = Math.max(1, $("bars").getBoundingClientRect().width);
  const barWidth = Math.max(4, (3 * CHART_WIDTH) / chartPx);
  const bars = Object.fromEntries(CAUSE_ORDER.map((c) => [c, ""]));
  let line = "M0 100";
  let running = 0;
  const shownNew = [];
  const shownSum = [];
  frames.forEach((_, i) => {
    let top = 100;
    let frameTotal = 0;
    for (const cause of causes) {
      const count = newPerFrame[cause][i];
      if (!count) continue;
      const height = Math.max(3, (count / scaleNew) * 100);
      top -= height;
      bars[cause] += `M${frameX(i) - barWidth / 2} ${top}h${barWidth}v${height}h${-barWidth}Z`;
      frameTotal += count;
    }
    running += frameTotal;
    shownNew.push(frameTotal);
    shownSum.push(running);
    line += `H${frameX(i)}V${100 - (running / scaleSum) * 100}`;
  });
  [...$("bars").children].forEach((path, i) => path.setAttribute("d", bars[CAUSE_ORDER[i]] || "M0 0"));
  $("cum-line").setAttribute("d", line);
  $("cum-area").setAttribute("d", line + `H${CHART_WIDTH}V100Z`);
  const hectares = (pixels) => pixels * 0.01;
  $("new-ha").textContent = formatHa(hectares(shownNew[state.frame]));
  $("sum-ha").textContent = formatHa(hectares(shownSum[state.frame]));
  $("max-new").textContent = formatHa(hectares(scaleNew));
  $("max-sum").textContent = formatHa(hectares(scaleSum));

  const position = (frameX(state.frame) / CHART_WIDTH) * 100 + "%";
  $("cursor").style.left = position;
  $("track-knob").style.left = position;
  $("track-done").style.width = position;
  $("month").value = state.frame;
  $("month").setAttribute("aria-valuetext", frameLabel(state.frame));
}

function planText(patch) {
  const words = t();
  if (patch.planned_felling === null || patch.planned_felling === undefined) return words.noData;
  if (patch.plan_year && patch.first_year < patch.plan_year) return fill(words.planAfter, { year: patch.plan_year });
  const verdict = patch.planned_felling ? words.yes + Math.round(patch.planned_felling_m3) + words.m3 : words.no;
  return verdict + words.planOf + patch.plan_year + words.planEnd;
}

function ownerText(patch) {
  return ownerName(patch.owner_en, patch.owner_bg);
}

function renderSide() {
  const words = t();
  const pick = patches.find((p) => p.patch === state.pick);
  if (pick) {
    $("sel-title").textContent = formatHa(pick.area_ha) + words.forest;
    $("sel-when").textContent = pick.first_date === pick.last_date
      ? words.one + formatDay(pick.first_date)
      : words.many + formatDay(pick.first_date) + words.to + formatDay(pick.last_date);
    $("sel-cause").textContent = causeName(pick.cause);
    $("sel-owner").textContent = ownerText(pick);
    $("sel-plan").textContent = planText(pick);
  }
  const shown = patches.filter((p) => !state.off.has(p.cause));
  $("list-title").textContent = words.list + " (" + shown.length + ")";
  $("rows").replaceChildren(...shown.map((p) => {
    const box = el("span", { class: "box" });
    box.style.background = CAUSE_COLOURS[p.cause];
    const button = el("button", { type: "button", class: "row", "aria-pressed": String(p.patch === state.pick) }, [
      box,
      el("span", { class: "when", text: formatDay(p.first_date) }),
      el("span", { class: "size", text: formatHa(p.area_ha) }),
    ]);
    button.addEventListener("click", () => choosePatch(p));
    return button;
  }));
}

// Events: the press timeline from the data, with two lines worked out from our own alerts.
function satelliteEvents() {
  const words = t();
  const events = [];
  const unplanned = patches.filter((p) => p.planned_felling === false).sort((a, b) => a.first_date.localeCompare(b.first_date));
  if (unplanned.length) {
    const first = unplanned[0];
    const sameMonth = unplanned.filter((p) => p.firstFrame === first.firstFrame);
    const hectares = sameMonth.reduce((sum, p) => sum + p.area_ha, 0);
    events.push({ sort: first.first_date, date: formatDay(first.first_date), text: fill(words.firstUnplanned, { ha: formatHa(hectares) }), satellite: true });
  }
  const perMonth = {};
  for (const row of alertRows) perMonth[row.date.slice(0, 7)] = (perMonth[row.date.slice(0, 7)] || 0) + 1;
  const biggest = Object.keys(perMonth).reduce((a, b) => (perMonth[b] > perMonth[a] ? b : a));
  events.push({ sort: biggest, date: monthName(biggest), text: fill(words.biggestMonth, { ha: formatHa(perMonth[biggest] * 0.01) }), satellite: true });
  return events;
}

function renderStory() {
  const words = t();
  const press = area.events.map((e) => ({
    sort: e.sort, date: e["date_" + state.lang], text: e["text_" + state.lang], source: e["source_" + state.lang], url: e.url,
  }));
  const events = [...satelliteEvents(), ...press].sort((a, b) => a.sort.localeCompare(b.sort));
  $("events").replaceChildren(...events.map((e) => {
    const source = e.satellite ? el("a", { href: "#data", text: words.satellite }) : el("a", { href: e.url, text: e.source, rel: "noopener" });
    return el("li", {}, [el("strong", { class: e.satellite ? "satellite" : "", text: e.date }), el("span", {}, [e.text + " ", source])]);
  }));

  const years = alertRows.map((r) => Number(r.date.slice(0, 4)));
  const unplannedShare = summary.by_planned_felling.find((row) => row.label === "False");
  const numbers = [
    { value: formatHa(summary.alerted_ha), text: fill(words.alertedTotal, { from: Math.min(...years), to: Math.max(...years) }), source: words.satellite, url: "#data" },
  ];
  if (unplannedShare) {
    numbers.push({ value: formatHa(unplannedShare.alerted_ha), text: words.alertedUnplanned, source: words.satelliteAndAgency, url: "#data" });
  }
  for (const n of area.press_numbers) {
    numbers.push({ value: n["value_" + state.lang], text: n["text_" + state.lang], source: n["source_" + state.lang], url: n.url });
  }
  $("numbers").replaceChildren(...numbers.map((n) => el("div", {}, [
    el("dt", { text: n.value }),
    el("dd", {}, [n.text + " ", el("a", { href: n.url, text: n.source, rel: "noopener" })]),
  ])));
}

// ---------- the selected pixel's history ----------

function renderPixel() {
  const words = t();
  const pixel = state.pixel;
  $("pixel-cursor").style.left = (frameX(state.frame) / CHART_WIDTH) * 100 + "%";
  if (!pixel) {
    $("pixel-where").textContent = words.pixelHint;
    return;
  }
  const [lon, lat] = fromPixel(pixel.x + 0.5, pixel.y + 0.5);
  $("pixel-where").textContent = fill(words.pixelAt, { lat: formatNumber(lat, 5), lon: formatNumber(lon, 5) });
  const lines = $("pixel-svg").querySelectorAll("path[data-cause]");
  const causes = causesOn();
  const alerts = (alertsByPixel.get(pixel.x + "," + pixel.y) || []).filter((row) => causes.includes(row.cause));
  $("pixel-alert-lines").replaceChildren(...alerts.map((row) => {
    const x = timeX(Date.parse(row.date));
    return svgEl("path", { d: `M${x} 0V100`, stroke: "#D9500F", "stroke-width": 2, "stroke-dasharray": "5 4", "vector-effect": "non-scaling-stroke" });
  }));
  if (!state.ready) {
    lines.forEach((line) => line.setAttribute("d", "M0 0"));
    $("pixel-total").setAttribute("d", "M0 0");
    $("pixel-legend").replaceChildren(el("span", { class: "muted", text: words.loading }));
    return;
  }
  // Not scored at any frame: not forest (early frames are empty for every pixel, before the model's warm-up ends).
  if (frames.every((_, i) => valueAt(CAUSE_ORDER[0], i, pixel.x, pixel.y) === null)) {
    lines.forEach((line) => line.setAttribute("d", "M0 0"));
    $("pixel-total").setAttribute("d", "M0 0");
    $("pixel-legend").replaceChildren(el("span", { text: words.pixelOutside }));
    return;
  }
  const series = Object.fromEntries(causes.map((c) => [c, frames.map((_, i) => valueAt(c, i, pixel.x, pixel.y) ?? 0)]));
  const total = frames.map((_, i) => Math.min(100, causes.reduce((sum, c) => sum + series[c][i], 0)));
  const toPath = (values) => values.map((v, i) => (i ? "L" : "M") + frameX(i) + " " + (100 - v)).join("");
  lines.forEach((line) => line.setAttribute("d", causes.includes(line.dataset.cause) ? toPath(series[line.dataset.cause]) : "M0 0"));
  if (!causes.length) {
    $("pixel-total").setAttribute("d", "M0 0");
    $("pixel-legend").replaceChildren(el("span", { class: "muted", text: words.pixelNone }));
    return;
  }
  $("pixel-total").setAttribute("d", toPath(total));

  const totalName = causes.length === CAUSE_ORDER.length ? words.pixelTotal : words.pixelChosen;
  const entries = [el("span", { class: "total" }, [el("i"), totalName + ": " + total[state.frame] + " %"])];
  for (const cause of causes) {
    const swatch = el("i");
    swatch.style.background = CAUSE_COLOURS[cause];
    entries.push(el("span", {}, [swatch, causeName(cause) + ": " + series[cause][state.frame] + " %"]));
  }
  for (const row of alerts) {
    entries.push(el("span", { class: "alert", text: fill(words.pixelAlert, { date: formatDay(row.date), cause: causeName(row.cause), folds: row.folds }) }));
  }
  $("pixel-legend").replaceChildren(...entries);
}

// ---------- actions ----------

function setImagery(imagery) {
  state.imagery = imagery;
  render();
}

function toggleOwner(owner) {
  if (state.ownerOff.has(owner)) state.ownerOff.delete(owner);
  else state.ownerOff.add(owner);
  render();
}

function choosePixel(gx, gy) {
  const x = Math.floor(gx);
  const y = Math.floor(gy);
  if (x < 0 || y < 0 || x >= W || y >= H) return;
  state.pixel = { x: x, y: y };
  render();
}

function toggleCause(cause) {
  if (state.off.has(cause)) state.off.delete(cause);
  else state.off.add(cause);
  render();
}

function setFrame(frame) {
  stopPlaying();
  state.frame = frame;
  render();
}

function choosePatch(patch) {
  stopPlaying();
  state.pick = patch.patch;
  state.frame = Math.max(state.frame, patch.firstFrame);
  render();
}

function stepFrame(step) {
  setFrame(Math.min(frames.length - 1, Math.max(0, state.frame + step)));
}

function stopPlaying() {
  clearInterval(timer);
  timer = null;
  state.playing = false;
}

function togglePlay() {
  if (state.playing) {
    stopPlaying();
    render();
    return;
  }
  state.playing = true;
  if (state.frame >= frames.length - 1) state.frame = 0;
  render();
  timer = setInterval(() => {
    if (state.frame >= frames.length - 1) {
      stopPlaying();
    } else {
      state.frame += 1;
    }
    render();
  }, PLAY_MS);
}

function setLanguage(lang) {
  state.lang = lang;
  try {
    localStorage.setItem("forestwatch-lang", lang);
  } catch (error) {
    // Storage blocked: the choice lasts until the page is closed.
  }
  render();
}

// A click picks the smallest shown patch whose box holds the point (small ones sit inside big ones).
function pickAt(x, y) {
  const margin = 1.5;
  const hits = patches.filter((p) => p.firstFrame <= state.frame && !state.off.has(p.cause)
    && x > p.box[0] - margin && x < p.box[2] + margin && y > p.box[1] - margin && y < p.box[3] + margin);
  hits.sort((a, b) => a.pixels - b.pixels);
  if (hits.length) choosePatch(hits[0]);
}

function hoverAt([gx, gy]) {
  const x = Math.floor(gx);
  const y = Math.floor(gy);
  if (x < 0 || y < 0 || x >= W || y >= H) return;
  if (state.hover && state.hover.x === x && state.hover.y === y) return;
  state.hover = { x: x, y: y };
  renderMaps();
}

function bindMapPointer(svg) {
  svg.addEventListener("pointerdown", (event) => {
    grab = { x: event.clientX, y: event.clientY, bounds: svg.getBoundingClientRect(), view: frame(), moved: false };
    if (state.zoom > 1) svg.setPointerCapture(event.pointerId);
  });
  svg.addEventListener("pointermove", (event) => {
    if (!grab) {
      hoverAt(gridPointAt(event, svg.getBoundingClientRect(), frame()));
      return;
    }
    const dx = event.clientX - grab.x;
    const dy = event.clientY - grab.y;
    if (Math.abs(dx) + Math.abs(dy) > 6) grab.moved = true;
    if (grab.moved && state.zoom > 1) {
      state.cx = grab.view.x + grab.view.w / 2 - (dx / grab.bounds.width) * grab.view.w;
      state.cy = grab.view.y + grab.view.h / 2 - (dy / grab.bounds.height) * grab.view.h;
      renderMaps();
    }
  });
  svg.addEventListener("pointerup", (event) => {
    const held = grab;
    grab = null;
    if (!held || held.moved) return;
    const point = gridPointAt(event, held.bounds, held.view);
    hoverAt(point);
    choosePixel(point[0], point[1]);
    pickAt(point[0], point[1]);
  });
  svg.addEventListener("pointercancel", () => (grab = null));
  svg.addEventListener("pointerleave", (event) => {
    if (event.pointerType === "mouse" && !grab) {
      state.hover = null;
      renderMaps();
    }
  });
}

function bindChartPointer(chart) {
  const pick = (event) => {
    const bounds = chart.getBoundingClientRect();
    const share = Math.min(1, Math.max(0, (event.clientX - bounds.left) / bounds.width));
    setFrame(frameNearest(share));
  };
  chart.addEventListener("pointerdown", (event) => {
    chart.setPointerCapture(event.pointerId);
    pick(event);
  });
  chart.addEventListener("pointermove", (event) => {
    if (chart.hasPointerCapture(event.pointerId)) pick(event);
  });
}

function bindEvents() {
  for (const button of document.querySelectorAll("[data-lang]")) button.addEventListener("click", () => setLanguage(button.dataset.lang));
  for (const button of document.querySelectorAll("[data-zoom]")) button.addEventListener("click", () => zoomBy(button.dataset.zoom === "in" ? ZOOM_STEP : 1 / ZOOM_STEP));
  $("play").addEventListener("click", togglePlay);
  $("previous").addEventListener("click", () => stepFrame(-1));
  $("next").addEventListener("click", () => stepFrame(1));
  // Left and right arrow keys step too, unless the visitor is using a slider or a list.
  document.addEventListener("keydown", (event) => {
    const busy = ["INPUT", "SELECT", "TEXTAREA"].includes(document.activeElement.tagName);
    if (busy || event.altKey || event.ctrlKey || event.metaKey) return;
    if (event.key === "ArrowLeft") stepFrame(-1);
    if (event.key === "ArrowRight") stepFrame(1);
  });
  $("compare").addEventListener("click", () => {
    state.compare = !state.compare;
    render();
  });
  $("hires-before").addEventListener("change", (event) => {
    state.hiresBefore = Number(event.target.value);
    state.compare = true;
    render();
  });
  $("hires-after").addEventListener("change", (event) => {
    state.hiresAfter = Number(event.target.value);
    render();
  });
  $("owner-opacity").addEventListener("input", (event) => {
    state.ownerOpacity = Number(event.target.value) / 100;
    renderMaps();
  });
  $("cut").addEventListener("input", (event) => {
    state.cut = Number(event.target.value);
    renderMaps();
  });
  $("month").addEventListener("input", (event) => setFrame(Number(event.target.value)));
  // Charts are to scale by date: a click or drag picks the frame nearest in time to the pointer.
  for (const chart of [$("charts"), document.querySelector(".pixel-chart")]) bindChartPointer(chart);
  $("all-on").addEventListener("click", () => {
    state.off.clear();
    render();
  });
  $("all-off").addEventListener("click", () => {
    CAUSE_ORDER.forEach((c) => state.off.add(c));
    render();
  });
  $("owners-on").addEventListener("change", (event) => {
    state.owners = event.target.checked;
    if (state.owners) state.ownerOff.clear();
    render();
  });
  $("edge-on").addEventListener("change", (event) => {
    state.edge = event.target.checked;
    renderMaps();
  });
  for (const [input, box] of [[$("cut"), $("photo-frame")], [$("month"), $("charts")]]) {
    input.addEventListener("focus", () => box.classList.add("focused"));
    input.addEventListener("blur", () => box.classList.remove("focused"));
  }
  bindMapPointer($("photo-svg"));
  bindMapPointer($("model-svg"));
}

start().catch((error) => {
  console.error(error);
  $("page").hidden = true;
  $("load-failed").hidden = false;
  $("load-failed").textContent = STRINGS[savedLanguage()].loadFailed;
});
