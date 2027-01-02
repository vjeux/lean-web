// What an element shows of a file: its size, and how bright its picture is in the four corners, the two above first and the left one first.
async function answer({ format, data }) {
  const bytes = Uint8Array.from(data.match(/../g) ?? [], (digits) => parseInt(digits, 16));
  const address = URL.createObjectURL(new Blob([bytes], { type: `image/${format}` }));
  const image = new Image();
  image.src = address;
  try {
    await image.decode();
  } catch {
    return { error: "no picture" };
  } finally {
    URL.revokeObjectURL(address);
  }
  const canvas = document.createElement("canvas");
  canvas.width = image.naturalWidth;
  canvas.height = image.naturalHeight;
  const context = canvas.getContext("2d");
  context.drawImage(image, 0, 0);
  const bright = (x, y) => context.getImageData(x, y, 1, 1).data[0];
  const [right, bottom] = [canvas.width - 1, canvas.height - 1];
  return {
    size: [canvas.width, canvas.height],
    corners: [bright(0, 0), bright(right, 0), bright(0, bottom), bright(right, bottom)],
  };
}
