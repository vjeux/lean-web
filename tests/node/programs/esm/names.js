import { order } from './later.js';
export let changed = 1;
export function change() { changed += order.length; }
export default () => 'default';
export { order as 'another name' };
