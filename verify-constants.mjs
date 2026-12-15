// Cross-check the rational constants in Derivation.md. Weight units below
// are hundredths, logarithms are bounded by rational series, never Math.log.
import assert from 'node:assert/strict';
const d = [1,2,3,4,6,12], c = [130,-100,-221,-40,16,12];
function W(k) {return c.reduce((s,a,i)=>s+a*Math.floor(k/d[i]),0);}
assert.equal(W(12),0);
const values = Array.from({length:12},(_,i)=>W(i));
assert.deepEqual(values,[0,130,160,69,59,189,14,144,134,43,73,203]);
for(let k=0;k<12;k++){
  const tax = k===0 ? 0 : Math.min(0,50*k-300); // scale by 300
  const gain = (k<3?0:k<5?120:132)*k;
  assert(tax+gain+3*W(k)>=138*k);
}
function coeff(f){return -c.reduce((s,a,i)=>s+a*(12/d[i])*f[i],0);}
assert.equal(coeff([0,1,0,2,1,2]),784);
assert.equal(coeff([0,0,1,0,1,1]),840);
assert(c.reduce((s,a)=>s+Math.abs(a),0)<600);
// If z=1/q, then 2 atanh(z)=log((q+1)/(q-1)). Each term is
// rounded down; the remaining tail is at most 2 z^(2r+1)/(1-z^2).
const D=10n**18n;
function logbox(q) {
  const r=36n;
  let low=0n;
  for(let a=1n;a<=2n*r-1n;a+=2n) low+=2n*D/(a*q**a);
  return [low,low+r+1n+2n*D*q*q/(q**(2n*r+1n)*(q*q-1n))];
}
const [l2,h2]=logbox(3n), [l3,h3]=logbox(2n);
assert(l2>693147180n*10n**9n && h2<693147181n*10n**9n);
assert(h3*100n<110n*D);
assert(784n*h2+840n*h3<1476n*D);
assert(100n*(14n*l2+l3)>1079n*D); // 49152 = 3*2^14
// Bounds on c derived from the certificate at M=3, times 10^5 or 10^4.
assert(94281n**2n*9n>=8n*10n**10n);
assert(97979n**2n*25n<=24n*10n**10n);
assert(995n**2n*144n<=143n*10n**6n);
assert((2n*8n*100000n+23n*40026n)*10000n>=33418n*94281n*8n);
for(const [m,j,s] of [[3n,40026n,0n],[5n,44000n,97979n],[12n,46000n,99500n]]){
  assert(3n*m*j<=2n*(m-1n)*100000n);
  if(s) assert(33418n*s*8n>=(2n*8n*100000n+23n*j)*10000n);
}
// Coefficient of n: (19/150)(979/100) - 123/100 - 6/1024.
const den=150n*100n*1024n;
const num=19n*979n*1024n-123n*150n*1024n-6n*150n*100n;
assert(num*1000n>4n*den);
assert(num*49152n>59n*den);
console.log('Period, local gains, log bounds and cutoff verified. Margin:',num+'/'+den,'> 0.004');
