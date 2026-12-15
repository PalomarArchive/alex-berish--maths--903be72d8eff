// Optional witness generator. The Lean proof does not trust or run it.
// Usage: node witnesses.mjs | diff - Brocard/Windows.lean
const generate = function (n,base=0){
 let plist=[],T=1n,prime=p=>{for(let i=3;i*i<=p;i+=2)if(p%i===0)return false;return true}
 let b=base||Math.ceil(n/4)*4;for(let i=3;plist.length<40;i+=4)if(prime(b+i)){plist.push(b+i);T*=BigInt(b+i)}
 let r=plist.map(_=>1),w=[],pw=(a,p)=>{let e=(p-3)/4,v=1;while(e>0){if(e%2)v=v*a%p;a=a*a%p;e=Math.floor(e/2)}return v},len=1
 while(2**len<plist[plist.length-1])len++;
 let maxi=0;
 for(let i=0;i<n;i++){
 let t=0,p=0;for(let l=0;l<plist.length;l++){
   let q=plist[l],a=r[l]+1;r[l]=(i+1)*r[l]%q;
   if(!p&&i!==4&&i!==5&&i!==7){
   let s=pw(a,q);if(((s*s%q)*a+1)%q===0){p=q;t=s;maxi=Math.max(maxi,l)}}
 }
 if(!p&&i!==4&&i!==5&&i!==7)throw Error(i)
 w.push(!p?0:t+2**len*((p-b-3)/4))
 }
 plist=plist.slice(0,maxi+1);T=plist.reduce((x,p)=>x*BigInt(p),1n)
 let width=Math.ceil(Math.log2(Math.max(...w.slice(0,10000))+1));while(w.some(v=>v>=2**width))width++
 return {n,b,plist,T:T.toString(),len,width,w}
};
function sieve(r,step=768) {
 const M=BigInt(r.T),b=r.b/4,R=2**r.width,L=2**r.len;
 let f=1n,s='module\n\npublic import Brocard.Check\n\n@[expose] public section\n\nnamespace Brocard.Cert\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 3000000\n\n';
 let chunks=[];
 for(let i=0;i<r.n;i+=step){
   let k=Math.min(step,r.n-i),g=f;
   for(let j=1;j<=k;j++)g=g*BigInt(i+j)%M;
   let word='0x'+r.w.slice(i,i+k).reduceRight((v,w)=>(v<<BigInt(r.width))|BigInt(w),0n).toString(16);
   s+='theorem block'+i+' : Window '+M+' '+i+' '+(i+k)+' '+f+' '+g+' :=\n  window_of_sweep '+M+' '+b+' '+R+' '+L+' '+k+' '+i+' '+f+'\n    '+word+'\n    '+g+' (by decide +kernel)\n\n';
   chunks.push('block'+i); f=g;
 }
 while(chunks.length>1){
   const next=[];
   for(let j=0;j<chunks.length;j+=2)next.push(j+1===chunks.length?chunks[j]:'(join '+chunks[j]+' '+chunks[j+1]+')');
   chunks=next;
 }
 return s+'theorem small {n m : ℕ} (hn : n < '+r.n+') (he : n.factorial + 1 = m^2) :\n    n = 4 ∨ n = 5 ∨ n = 7 := by\n  have hw := '+chunks[0]+'\n  exact (hw (by decide)).2 n m (Nat.zero_le _) hn he\n\nend Brocard.Cert\n'
}
process.stdout.write(sieve(generate(49152)))
