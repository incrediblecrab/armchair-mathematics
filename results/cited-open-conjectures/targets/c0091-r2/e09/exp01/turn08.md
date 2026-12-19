```python
import itertools, subprocess, tempfile
from pathlib import Path
from collections import Counter

def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
pm=[[ids[canon([a for j in p for a in t[2*j:2*j+2]])] for t in states] for p in itertools.permutations(range(3))]
H="300180603000000 1400a00300306d9eb 38e1c701f8f00000 14000a02d5035231c30 1dc03e01e87c05000000 181438e0c300d8f66c7c 1c1c38e18501b007dbf3 c18170afb57bb7a00382 1c1c30e1c70178f7f46c 1dc17d0bd85bc007dc78 c0dd45ee383a3f06d868 1dc1bb6df377def00000 d55dfdefe861fec00000 1c1df8efc0703f0703f3 1dc1f80ff871c7c71c70 c1ddc6cc3f7e1d37ec5c dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3"
mins=sorted({sum(1<<j for i,j in enumerate(p) if m>>i&1) for m in (int(x,16) for x in H.split()) for p in pm},key=lambda m:(m.bit_count(),m))
bare=0x182
tri=mins[0]
cores=[int(x,16) for x in "300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
assert all(any(c&m==c for c in cores) for m in mins)
D=list(itertools.permutations(range(4),2)); mp={d:i for i,d in enumerate(D)}
def rotword(row,shift,sgn):
    t=canon(tuple(c for i in range(7) for c in row[(shift+sgn*i)%7]))
    return tuple(mp[t[i:i+2]] for i in range(0,14,2))
# Enumerate all pinned spoke words that an all-bare seven-cycle accepts.
barewords=set()
for v in itertools.product(range(4),repeat=7):
    if v!=canon(v) or any(v[i]==v[i-1] for i in range(7)):continue
    for e in itertools.product(*[tuple(c for c in range(4) if c!=v[i] and len({c,v[i-1],v[(i+1)%7]})==2) for i in range(7)]):
        row=list(zip(v,e));barewords.add(rotword(row,0,1))
reps=set()
for w in barewords:
    row=[D[i] for i in w];reps.add(min(rotword(row,s,sg) for s in range(7) for sg in (-1,1)))
print("all-bare admissible spoke words modulo colour permutations",len(barewords),"also modulo dihedral",len(reps),flush=True)
# For each concrete spoke word, decide whether *every* combination of
# site options closes the cycle. Antichains of seam matrices retain all
# possible obstructions, since Boolean composition is inclusion-monotone.
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using V=vector<int>;using M=array<U,12>;using F=vector<M>;
int bit(int x){return 1<<x;}
struct Matrix{M m;int count;};
bool sub(const M&a,const M&b){for(int i=0;i<12;i++)if(a[i]&~b[i])return false;return true;}
F minimal(F p){sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());vector<Matrix>q;for(auto&a:p){int c=0;for(U x:a)c+=__builtin_popcount(x);if(!c)return {M{}};q.push_back({a,c});}
 sort(q.begin(),q.end(),[](auto&a,auto&b){return a.count<b.count;});F r;for(auto&a:q){bool ok=true;for(auto&b:r)if(sub(b,a.m)){ok=false;break;}if(ok)r.push_back(a.m);}return r;}
M mult(const M&a,const M&b){M r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
bool compatible(const M&a,const M&bt){for(int i=0;i<12;i++)if(a[i]&bt[i])return true;return false;}
M trans(const M&a){M b{};for(int i=0;i<12;i++){int t=a[i];while(t){b[__builtin_ctz(t)]|=bit(i);t&=t-1;}}return b;}
F readtab[12];map<V,F> cache,revCache;
const F& prod(const V&w){auto it=cache.find(w);if(it!=cache.end())return it->second;
 if(w.size()==1)return cache[w]=minimal(readtab[w[0]]);
 V a(w.begin(),w.end()-1),b{w.back()};auto&x=prod(a);auto&y=prod(b);F f;
 for(auto&u:x)for(auto&v:y){M m=mult(u,v);if(m==M{})return cache[w]={m};f.push_back(m);}
 return cache[w]=minimal(move(f));}
bool robust(const V&w){V a(w.begin(),w.begin()+3),b(w.begin()+3,w.end());
 auto&x=prod(a);if(x[0]==M{})return false;auto it=revCache.find(b);
 if(it==revCache.end()){auto&y=prod(b);F f;for(auto&m:y)f.push_back(trans(m));it=revCache.emplace(b,move(f)).first;}
 for(auto&u:x)for(auto&v:it->second)if(!compatible(u,v))return false;return true;}
int main(int argc,char**argv){ifstream f(argv[1]);int n;f>>n;for(int k=0;k<n;k++)for(int s=0;s<12;s++){M m;for(auto&x:m)f>>x;readtab[s].push_back(m);}
 int total=0,yes=0;ofstream res(argv[3]);ifstream words(argv[2]);V w(7);while(words>>w[0]){for(int j=1;j<7;j++)words>>w[j];total++;if(robust(w)){for(int v:w)res<<v<<" ";res<<"\n";yes++;}}
 cout<<"universal words "<<yes<<"/"<<total<<" cached products "<<cache.size()<<endl;}
'''
def optmin(ms):return sorted({m for m in ms if not any(n!=m and n&m==n for n in ms)})
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"c.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","c.cpp","-o","run"],cwd=p,check=True)
    words=sorted(reps)
    fams=[("bare-or-triangle",[tri,bare]),("all-shores-or-bare",optmin([*mins,bare])),("seven-cores-or-bare",optmin([*cores,bare]))]
    for name,ms in fams:
        with (p/"mat").open("w") as f:
            print(len(ms),file=f)
            for m in ms:
                for s in D:
                    print(*[sum(1<<j for j,(b,y) in enumerate(D) if m>>ids[canon((a,x,b,y,*s))]&1) for x,a in D],file=f)
        (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
        print("test",name,"options",len(ms),flush=True)
        try:
            subprocess.run(["./run","mat","words","result"],cwd=p,check=True,timeout=78)
        except subprocess.TimeoutExpired:
            print("time cap");break
        passed=[tuple(map(int,t.split())) for t in (p/"result").read_text().splitlines()]
        print("first robust spoke words",["/".join("".join(map(str,D[i])) for i in w) for w in passed[:3]],flush=True)
        if not passed:break
        # The full set of actual options is dihedral-invariant. The seven
        # sufficient cores need not be reflection invariant, so use all images
        # when testing those instead of assuming dihedral invariance there.
        if name=="all-shores-or-bare":
            words=sorted({rotword([D[i] for i in w],r,s) for w in passed for r in range(7) for s in (-1,1)})
            print("transfer robust actual words",len(passed),"base12",*[sum(x*12**i for i,x in enumerate(w)) for w in passed[:200]],flush=True)
        else:words=passed
```
