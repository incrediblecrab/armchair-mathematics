```python
from pathlib import Path
from tempfile import mkdtemp
import shutil, subprocess, itertools
import numpy as np

work = Path(mkdtemp(prefix="ninefaces_", dir=".")).resolve()
print("work directory:", work.name, flush=True)

# Generate embedded cores, not just abstract graphs: a separating pair can
# admit inequivalent embeddings. A map is the opposite-dart involution with
# vertex rotations (0 1 2), (3 4 5), ...
gen = r'''
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Map=string;
int rot(int a,int s=1){return a-a%3+(a%3+s)%3;}
vector<vector<int>> faces(const Map&o){
    vector<vector<int>> f; bool used[48]={};
    for(int i=0;i<(int)o.size();++i) if(!used[i]){
        f.push_back({}); int j=i;
        do{used[j]=true; f.back().push_back(j); j=rot(o[j]);}while(j!=i);
    }
    return f;
}
Map canon(const Map&o){
    int n=o.size(), sz[48], key[48], mx=-1;
    auto f=faces(o);
    for(auto &t:f)for(int d:t)sz[d]=t.size();
    for(int d=0;d<n;d++){
        int a=sz[d],b=sz[(int)o[d]];
        key[d]=64*max(a,b)+min(a,b); mx=max(mx,key[d]);
    }
    Map best(n,100);
    for(int r=0;r<n;r++)if(key[r]==mx)for(int s:{1,2}){
        int id[48],order[48],used=0,cmp=0; fill(id,id+n,-1);
        auto add=[&](int d){for(int k=0;k<3;k++,d=rot(d,s)){
            id[d]=used; order[used++]=d;
        }};
        add(r); Map z(n,0);
        for(int i=0;i<n;i++){
            int b=o[order[i]]; if(id[b]<0)add(b); z[i]=id[b];
            if(!cmp && z[i]!=best[i])cmp=z[i]<best[i]?-1:1;
            if(cmp>0)break;
        }
        if(cmp<0)best=z;
    }
    return best;
}
Map insert_chord(Map o,int a,int b){
    int x=o.size(), y=x+3, A=o[a],B=o[b]; o.resize(y+3);
    auto link=[&](int u,int v){o[u]=v;o[v]=u;};
    link(x+1,y+1);
    if(a==b){link(a,x);link(x+2,y);link(y+2,A);}
    else{link(a,x);link(x+2,A);link(b,y);link(y+2,B);}
    return o;
}
int main(){
    Map initial; for(int i:{3,5,4,0,2,1})initial.push_back(i);
    vector<Map> cur{canon(initial)};
    for(int F=3;F<=10;F++){
        sort(cur.begin(),cur.end());
        ofstream out("cores"+to_string(F)+".bin",ios::binary);
        int simple_duals=0;
        for(auto&o:cur){
            out.write(o.data(),o.size());
            auto fs=faces(o); if((int)fs.size()!=F)return 2;
            int face[48];for(int j=0;j<F;j++)for(int d:fs[j])face[d]=j;
            bool pairseen[10][10]={},simple=true;
            for(int d=0;d<(int)o.size();d++)if(d<o[d]){
                int a=face[d],b=face[(int)o[d]];if(a>b)swap(a,b);
                if(a==b||pairseen[a][b])simple=false;
                pairseen[a][b]=true;
            }
            simple_duals+=simple;
        }
        cout<<"faces "<<F<<" embedded cores "<<cur.size()
            <<" simple duals "<<simple_duals<<endl;
        if(F==10)break;
        unordered_set<Map> nxt;
        for(auto&o:cur)for(auto &f:faces(o))
            for(int i=0;i<(int)f.size();i++)for(int j=i;j<(int)f.size();j++)
                nxt.insert(canon(insert_chord(o,f[i],f[j])));
        cur.assign(nxt.begin(),nxt.end());
    }
}
'''
(work/"gen.cpp").write_text(gen)
cc = shutil.which("c++") or shutil.which("g++")
if cc:
    p = subprocess.run([cc, "-O3", "-std=c++17", "gen.cpp", "-o", "gen"],
                       cwd=work, capture_output=True, text=True)
    if p.returncode:
        print("compiler:", p.stderr[:800])
    else:
        try:
            subprocess.run([str(work/"gen")], cwd=work, check=True, timeout=100)
        except subprocess.TimeoutExpired:
            print("core generation time limit", flush=True)
else:
    print("no native compiler; prism computation is pure Python")

lib = r'''
from functools import lru_cache
from itertools import combinations
import numpy as np

triples = [sum(1<<j for j in c) for c in combinations(range(7),3)]
ok = np.array([[(3-c<=l//2 if l%2==0 else c<=l//2)
                for c in range(4)] for l in range(10)],dtype=bool)
compat = [[sum(1<<j for j,b in enumerate(triples) if ok[l,(a&b).bit_count()])
           for a in triples] for l in range(10)]
full=(1<<35)-1

@lru_cache(maxsize=131072)
def image(l,d):
    m=0
    while d and m!=full:
        t=d&-d; d-=t; m|=compat[l][t.bit_length()-1]
    return m

def color(edges,L):
    n=max(max(e) for e in edges)+1
    adj=[[] for _ in range(n)]
    for (a,b),l in zip(edges,L):
        if l<6:
            adj[a].append((b,int(l))); adj[b].append((a,int(l)))
    def search(dom,q):
        while q:
            a=q.pop()
            for b,l in adj[a]:
                t=dom[b]&image(l,dom[a])
                if not t:return None
                if t!=dom[b]:dom[b]=t;q.append(b)
        v=min((i for i in range(n) if dom[i].bit_count()>1),
              key=lambda i:(dom[i].bit_count(),-len(adj[i])),default=-1)
        if v<0:return [triples[t.bit_length()-1] for t in dom]
        d=dom[v]
        while d:
            t=d&-d;d-=t;nd=dom.copy();nd[v]=t
            s=search(nd,[v])
            if s is not None:return s
        return None
    return search([1]+[full]*(n-1),[0])

def qualify(D,L):
    # With all weighted degrees 9, complementary shores have equal cuts.
    shores=[set(s) for k in (3,5) for s in combinations(range(10),k)
            if k==3 or 0 in s]
    incidence=np.array([[a in s and b in s for a,b in D] for s in shores],
                       dtype=np.int16)
    bounds=np.array([9 if len(s)==3 else 18 for s in shores])
    degrees=np.array([[v in e for e in D] for v in range(10)],dtype=np.int16)
    assert np.all(L@degrees.T==9)
    return np.concatenate([t[np.all(t@incidence.T<=bounds,axis=1)]
                           for t in np.array_split(L,max(1,(len(L)+999)//1000))])

def cover(E,L):
    uncovered=np.ones(len(L),dtype=bool); bank=[]; fail=[]
    while uncovered.any():
        i=int(uncovered.argmax()); s=color(E,L[i])
        if s is None:
            fail.append(i); uncovered[i]=False; continue
        c=np.array([(s[a]&s[b]).bit_count() for a,b in E])
        covered=ok[L,c].all(axis=1)
        assert covered[i] and all(x.bit_count()==3 for x in s)
        uncovered[covered]=False;bank.append(s)
    return bank,fail
'''
(work/"branch.py").write_text(lib)
exec(lib)

# Octagonal prism: let a_i,b_i be the two horizontal lengths, x_i
# the rung length at i. Exhaust the slice with all top lengths positive.
# Up to rotation a=(2,1,...,1); the bottom and rungs may contain zeros.
E = ([(i,(i+1)%8) for i in range(8)] +
     [(8+i,8+(i+1)%8) for i in range(8)] + [(i,8+i) for i in range(8)])
D = ([(8,i) for i in range(8)] + [(9,i) for i in range(8)] +
     [((i-1)%8,i) for i in range(8)])
a = (2,1,1,1,1,1,1,1)
rows=[]
for sep in itertools.combinations(range(16),7):
    z=(-1,)+sep+(16,)
    b=tuple(z[i+1]-z[i]-1 for i in range(8))
    q=[9-u-v for u,v in zip(a,b)]
    if min(q)<0 or sum(q[::2])!=sum(q[1::2]): continue
    for start in range(min(q[0],q[7])+1):
        x=[start]
        for i in range(7): x.append(q[i]-x[-1])
        if min(x)>=0 and x[-1]+x[0]==q[7]:rows.append(a+b+tuple(x))
L=qualify(D,np.array(rows,dtype=np.int16))
bank,fail=cover(E,L)
np.savez_compressed(work/"prism_slice.npz", lengths=L,
                    bank=np.array(bank,dtype=np.uint8),fail=np.array(fail,dtype=int))
print("octagonal prism, fixed exceptional top edge: degree solutions",len(rows),
      "admissible",len(L),"with a zero",int((L==0).any(axis=1).sum()),
      "verified overlap certificates",len(bank),"uncovered",len(fail))
if fail:print("first branch-triple failure",L[fail[0]].tolist())
```
