// Compare the vendored Lean files to a specified local checkout of openai/math.
// Usage from the project root: node check-sources.mjs /path/to/openai-math
import {execFileSync} from 'node:child_process';
import {readdirSync,readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {strict as assert} from 'node:assert';
const revision='d8a83e95f2784780115951f4e26343f0de305676';
const root=process.argv[2];
if(!root)throw Error('Specify an OpenAI math checkout containing commit '+revision);
const tree=execFileSync('git',['-C',root,'ls-tree','-r',revision,'--','lean/OAI/','lean/LICENSE'],
  {encoding:'utf8',maxBuffer:32*1024*1024});
const blobs=new Map(tree.trimEnd().split('\n').map(s=>{
  const [desc,path]=s.split('\t'); return [path.slice('lean/'.length),desc.split(' ')[2]];
}));
const expected=readFileSync('upstream-files.txt','utf8').trim().split('\n');
const actual=readdirSync('OAI',{recursive:true}).filter(f=>f.endsWith('.lean')).map(f=>'OAI/'+f.replaceAll('\\','/')).sort();
assert.equal(expected.length,806);
assert.deepEqual(actual,expected.slice().sort());
const modified=[];
for(const f of [...actual,'OAI/LICENSE']){
  const data=readFileSync(f);
  const sha=createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
  const k=f==='OAI/LICENSE'?'LICENSE':f;
  assert(blobs.has(k),'Unrecognized original '+k);
  if(sha!==blobs.get(k))modified.push(f);
}
console.log(JSON.stringify({revision,files:actual.length,modified},null,2));
if(readFileSync('lean-toolchain','utf8').trim()==='leanprover/lean4:v4.34.1'){
  assert.deepEqual(modified,[]);
} else {
  // Each compatibility change is visible in the patch; check the two file
  // lists agree. Use git apply --check in the pinned checkout to audit hunks.
  const patch=readFileSync('port-435.patch','utf8');
  const list=Array.from(patch.matchAll(/^\+\+\+ b\/(OAI\/.*\.lean)$/gm),m=>m[1]).sort();
  assert.deepEqual(modified,list);
}
