// Replay the finite certificate without Lean or the witness generator.
// Usage: node verify-windows.mjs [path/to/Brocard/Windows.lean]
import {readFileSync} from 'node:fs';
import {strict as assert} from 'node:assert';
import {createHash} from 'node:crypto';
const bytes = readFileSync(process.argv[2] ?? new URL('Brocard/Windows.lean', import.meta.url));
const rows = bytes.toString('utf8').split('\n');
const exceptions = new Map([[4,5],[5,11],[7,71]]);
let seen = 0, skipped = 0, blocks = 0, T, rem = 1n;
const moduli = new Map();
function power(a,n,p) {
  let u = 1n;
  while (n) {
    if (n & 1n) u = u*a%p;
    a = a*a%p;
    n >>= 1n;
  }
  return u;
}
for (let j=0; j<rows.length; ++j) {
  if (!rows[j].startsWith('theorem block')) continue;
  const decl = /^theorem block(\d+) : Window (\d+) (\d+) (\d+) (\d+) (\d+) :=$/.exec(rows[j]);
  assert(decl, 'unrecognized block header');
  const spec = rows.slice(j+1,j+4).join(' ').trim().split(/\s+/);
  assert.equal(spec[0], 'window_of_sweep');
  assert.deepEqual(spec.slice(10), ['(by','decide','+kernel)']);
  const [M,B,R,L,k,start,f,code,g] = spec.slice(1,10).map(BigInt);
  T ??= M;
  assert.deepEqual([M,B,R,L,k,start,f],[T,12288n,8388608n,65536n,768n,BigInt(seen),rem]);
  assert.deepEqual(decl.slice(1).map(BigInt),[start,T,start,start+k,f,g]);
  let w = code;
  for (let i=0; i<768; ++i) {
    const n = seen++, word = w & 0x7fffffn;
    w >>= 23n;
    if (exceptions.has(n)) {
      let fact=1;
      for (let v=1; v<=n; ++v) fact *= v;
      assert.equal(fact+1, exceptions.get(n)**2);
      ++skipped;
    } else {
      const p = 49155n + 4n*(word >> 16n), t = word & 65535n;
      const a = (rem+1n)%p;
      assert.equal(T%p,0n);
      assert.equal((a*t*t+1n)%p,0n,'failed encoded witness at n='+n);
      if (!moduli.has(p)) {
        for (let v=2n; v*v<=p; ++v) assert.notEqual(p%v,0n,'nonprime witness modulus');
        assert.equal(p%4n,3n);
        moduli.set(p,0);
      }
      // Independent exclusion: Euler's criterion does not use the supplied t.
      assert.equal(power(a,(p-1n)/2n,p),p-1n,'not a nonresidue at n='+n);
      moduli.set(p,moduli.get(p)+1);
    }
    rem = (rem*BigInt(seen))%T;
  }
  assert.equal(w,0n);
  assert.equal(rem,g);
  ++blocks;
}
assert.deepEqual([blocks,seen,skipped],[64,49152,3]);
console.log(JSON.stringify({blocks,range:'0 <= n < 49152',excluded:seen-skipped,solutions:[...exceptions],
  primes:moduli.size,sha256:createHash('sha256').update(bytes).digest('hex')},null,2));
