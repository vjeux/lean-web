// A text in a font that the question brings: how far the pen goes, and where something is drawn, read from the pixels.
let number = 0;
async function answer({ font, text, size, language, features, hasBox }) {
  const name = "sentence" + number++;
  const bytes = Uint8Array.from(font.match(/../g), (two) => parseInt(two, 16));
  const face = new FontFace(name, bytes.buffer);
  await face.load();
  document.fonts.add(face);
  const span = document.createElement("span");
  span.style.cssText = `position: absolute; white-space: pre; font: ${size}px ${name}`;
  span.style.fontFeatureSettings = features || "normal";
  if (language) span.lang = language;
  span.textContent = text;
  document.body.append(span);
  await document.fonts.ready;
  const width = span.getBoundingClientRect().width;
  let box = null;
  if (hasBox) {
    // a canvas has no property for features, so that its font brings them
    const drawn = new FontFace(`${name}-drawn`, bytes.buffer, features ? { featureSettings: features } : {});
    await drawn.load();
    document.fonts.add(drawn);
    const [left, base] = [600, 1000];
    const canvas = Object.assign(document.createElement("canvas"), { width: 2400, height: 1600 });
    const context = canvas.getContext("2d");
    context.font = `${size}px ${name}-drawn`;
    context.fillText(text, left, base);
    const own = context.measureText(text).width;
    if (Math.abs(own - width) > 0.5) throw new Error(`a canvas gives the text another width, ${own} for ${width}`);
    const { data } = context.getImageData(0, 0, canvas.width, canvas.height);
    for (let at = 3; at < data.length; at += 4) {
      if (data[at] < 128) continue;
      const [x, y] = [((at - 3) / 4) % canvas.width, Math.floor((at - 3) / 4 / canvas.width)];
      const [a, b, c, d] = [x - left, base - y - 1, x - left + 1, base - y];
      box = box ? [Math.min(box[0], a), Math.min(box[1], b), Math.max(box[2], c), Math.max(box[3], d)] : [a, b, c, d];
    }
  }
  span.remove();
  document.fonts.delete(face);
  return { width, box };
}
