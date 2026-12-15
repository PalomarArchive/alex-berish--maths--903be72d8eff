// Export just the two declarations with Lean's bundled exporter.
// This is a local independent check, not the official sandboxed Comparator run.
// Usage: in the 4.35 project: lake env node export.mjs Solution /new/output/dir
// A smaller smoke test uses Brocard.Windows instead of Solution.
import { openSync, closeSync, mkdirSync, writeFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { resolve, join } from 'node:path';

const [which, output] = process.argv.slice(2);
if (!['Solution', 'Challenge', 'Brocard.Windows'].includes(which) || !output)
  throw Error('Expected Challenge, Solution or Brocard.Windows followed by an output directory');
const root = resolve(output);
mkdirSync(root, {recursive: true});
const filename = join(root, which + '.ndjson');
const fd = openSync(filename, 'wx');
const names = which === 'Brocard.Windows' ? ['Brocard.Cert.small'] : ['Brocard.indices','Brocard.pairs'];
const args = [which, '--', ...names];
const result = spawnSync('leanexport', args, {stdio:['ignore',fd,'inherit']});
closeSync(fd);
if (result.status !== 0) throw result.error || Error('Exporter failed: ' + result.signal);
console.log('Exported:', filename);
if (which !== 'Challenge') {
  const cfg = join(root, which + '.nanoda.json');
  const config = {
    use_stdin: false, export_file_path: filename,
    permitted_axioms: ['propext', 'Quot.sound', 'Classical.choice'],
    unpermitted_axiom_hard_error: true, num_threads: 2,
    nat_extension: true, string_extension: true
  };
  writeFileSync(cfg, JSON.stringify(config, null, 2), {flag: 'wx'});
  const verdict = spawnSync('nanoda_bin', [cfg], {stdio:'inherit'});
  if (verdict.status !== 0) throw verdict.error || Error('Nanoda failed: ' + (verdict.signal ?? verdict.status));
  console.log('NanoDa passed:', names);
  const other = spawnSync('con-ron', ['--verified','--jobs=2','--progress=50000',filename], {stdio:'inherit'});
  if (other.status !== 0) throw other.error || Error('con-ron failed: ' + (other.signal ?? other.status));
  console.log('con-ron passed:', names);
}
