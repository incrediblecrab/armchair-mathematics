```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
import json, subprocess

word = "03030330300301111111422424424242"
n = len(word)
red = {(i,j) for i,j in combinations(range(n),2) if (int(word[i])-int(word[j]))%5 in (1,4)}
mask = hex(sum(1 << h for h,e in enumerate(combinations(range(n),2)) if e in red))
triangles = sum(all(e in red for e in combinations(c,2)) for c in combinations(range(n),3))

# Independent of all rank recurrences: visit every increasing 14-tuple once
# in lexicographic order and inspect its 13 required edges in traversal order.
src = r'''
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
int main(int argc,char** argv){
    if(argc!=2) return 1;
    std::string w=argv[1];
    const int n=w.size();
    bool red[32][32]={};
    if(n!=32) return 2;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        int d=std::abs(w[i]-w[j]); red[i][j]=(d==1 || d==4);
    }
    const int path[]={0,13,1,12,2,11,3,10,4,9,5,8,6,7};
    std::array<int,14> a;
    std::array<std::uint64_t,14> hist{};
    for(int i=0;i<14;++i)a[i]=i;
    for(;;){
        int r=0;
        while(r<13 && !red[a[path[r]]][a[path[r+1]]])++r;
        ++hist[r];
        int i=13;
        while(i>=0 && a[i]==n-14+i)--i;
        if(i<0)break;
        ++a[i];
        for(++i;i<14;++i)a[i]=a[i-1]+1;
    }
    for(auto x:hist)std::cout<<x<<" ";
    std::cout<<"\n";
}
'''
with TemporaryDirectory(prefix="pentagon-direct-tuples-") as tmp:
    p = Path(tmp)
    (p/"tuples.cpp").write_text(src)
    subprocess.run([which("c++") or which("g++"),"-O3","-std=c++17",str(p/"tuples.cpp"),
                    "-o",str(p/"tuples")],check=True)
    hist = list(map(int,subprocess.check_output([str(p/"tuples"),word],text=True,timeout=200).split()))
assert sum(hist)==comb(n,14) and hist[-1]==0 and triangles==0
print("lower word",word,"ordered red mask",mask)
print("red edges",len(red),"triangle tests",comb(n,3),"red triangles",triangles)
print("14-tuples",sum(hist),"histogram by number of initial blue traversal edges",hist,flush=True)

# Portable manifest: hashes refer to the uncompressed DIMACS / proof bytes
# produced by the self-contained generators, not to temporary pathnames.
weights = ["11166666","11266665","11366664","12566652","12466653"]
ru = [73307,72451,72688,253838,106621]
nodes = [6915773,16313466,26778424,5090850,763448]
cnf = [
 "2006709524d48cbaceed1ed6646a9c5ddeef6fc1d8b059a4abcf9e960fd9ff8c",
 "8140439202a91497f4a49b22b95c135ef48df1aa2fd24606761b07d9def83026",
 "3aa43b46b8ec063c5ef3f30aae8b0ff8cfcf468e86a838b24cdda5511d044b30",
 "0ed9932a359a6794008df49f2c4cc0e4943750a9ecfce45f754297b037aa8500",
 "359b044612f18dfbe75774827a72b804a43d9534c10829c91f951ba3cc62a71d"]
drup = [
 "f11d0650469ddb829f101b02b63d627b140e39e3d10ddd3c54b7690efc39ed1e",
 "daf32bf11e0e82e5379f81c1c9c15cf83e1eb66db5f2704d9c8b23285720ea79",
 "aec86db9b9d955029f821949b60cc4ad307934fb91b86b5a33186f069dd54908",
 "87da60c4eaa493e02bacf6ca719507bef357bd6878cd5d3b55a581f435e394f4",
 "6c395f6907ddc1ddb0a3a370ec8c1118e7f68f7de7274fdc19e5ba6b0a49afb2"]
bundle = []
for i,s in enumerate(weights):
    w = list(map(int,s))
    W = [v for v in range(8) for _ in range(w[v])]
    E = {(a,b) for a,b in combinations(range(33),2) if (W[a]-W[b])%8 in (1,4,7)}
    deg = [sum(v in e for e in E) for v in range(33)]
    alpha = max(sum(w[t] for t in range(8) if m>>t&1) for m in range(256)
                if all((t-u)%8 not in (1,4,7) for t,u in combinations([v for v in range(8) if m>>v&1],2)))
    assert alpha==13 and max(deg)<=13 and all(not all(e in E for e in combinations(c,2))
                                              for c in combinations(range(33),3))
    assert len(bytes.fromhex(cnf[i]))==len(bytes.fromhex(drup[i]))==32
    bundle.append(dict(weights=s,red=len(E),alpha=alpha,degree_hist=sorted(Counter(deg).items()),
                       rank_nodes=nodes[i],rup=ru[i],cnf=cnf[i],drup=drup[i]))
manifest = dict(lower=[word,mask,len(red),triangles,hist],wagner=bundle,
                incidence=[248,19,86375,"0d071691e5ccfd96f4a658be9df43e4485c827d2b212f5526831f6d25d6c20ba"],
                order_replay="94bfd0bca7948453d78312c9b20e3f02ed1910d80cb8667454cd4b3003a40b29")
data = json.dumps(manifest,sort_keys=True,separators=(",",":")).encode()
print(data.decode())
print("manifest SHA256",sha256(data).hexdigest(),"order RUP",sum(ru),
      "all RUP",86375+sum(ru),"rank-enumeration nodes",sum(nodes))
```
