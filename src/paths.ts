/** Verified files are named `*.verified.ts` (or `.mts` / `.cts`), so linters can tell them apart by glob. */
export function isVerifiedPath(path: string): boolean {
  return /\.verified\.[mc]?ts$/.test(path);
}
