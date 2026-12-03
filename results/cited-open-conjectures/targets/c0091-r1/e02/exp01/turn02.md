```python
from pathlib import Path
from itertools import product
from collections import Counter
import pickle, subprocess, numpy as np, time

W = Path("/tmp/fourport-qmfw3smd")
with (W/"census.pkl").open("rb") as f:
    parents, F = pickle.load(f)

def canonical(t):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in t)

# Boundary coordinates: (p0,p1,p2,p3,e0,e1,e2,e3), own then exterior.
# One orbit uses a single simultaneous permutation of ALL eight coordinates.
patterns = {}
for q in (4,5):
    pats = sorted({canonical(t) for t in product(range(q), repeat=8)
                   if all(t[i] != t[i+4] for i in range(4))})
    patterns[q] = pats
    ids = {p:i for i,p in enumerate(pats)}
    lut = np.full(q**8, -1, dtype=np.int32)
    for k in range(q**8):
        x = k
        t = []
        for j in range(8):
            t.append(x % q)
            x //= q
        if all(t[i] != t[i+4] for i in range(4)):
            lut[k] = ids[canonical(t)]
    lut.tofile(W/f"lut{q}")
with (W/"patterns.pkl").open("wb") as f:
    pickle.dump(patterns, f)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Search {
    int q,n,adj[16]{},ord[16]{},pos[16]{},color[16]{},pw[8]{},nb[4][2]{};
    vector<int> prior[16];
    vector<pair<int,int>> tests[16];
    const vector<int32_t>& lut;
    vector<unsigned char> sig;
    long long leaves=0;
    Search(int q_,int n_,const vector<int32_t>& l,int m):
        q(q_),n(n_),lut(l),sig((m+7)/8,0) {
        pw[0]=1; for(int i=1;i<8;i++) pw[i]=pw[i-1]*q;
    }
    void setup() {
        int done=0;
        for(int i=0;i<n;i++) {
            int best=-1,score=-100000;
            for(int v=0;v<n;v++) if(!(done>>v&1)) {
                int s=12*__builtin_popcount(unsigned(adj[v]&done));
                for(int u=4;u<n;u++) if(adj[u]>>v&1) {
                    int k=__builtin_popcount(unsigned(adj[u]&done));
                    s+=(k==2?22:k==1?3:0);
                }
                if(s>score) {score=s;best=v;}
            }
            ord[i]=best;pos[best]=i;done|=1<<best;
        }
        for(int v=0;v<n;v++) {
            vector<int> a;
            for(int u=0;u<n;u++) if(adj[v]>>u&1) {
                a.push_back(u);
                if(pos[u]<pos[v]) prior[pos[v]].push_back(u);
            }
            if(v<4) {if(a.size()!=2) abort(); nb[v][0]=a[0];nb[v][1]=a[1];}
            else {
                if(a.size()!=3) abort();
                sort(a.begin(),a.end(),[&](int u,int w){return pos[u]<pos[w];});
                tests[pos[a[2]]].emplace_back(a[0],a[1]);
            }
        }
    }
    void emit() {
        leaves++;
        int base=0,mask[4];
        for(int i=0;i<4;i++) {
            base+=color[i]*pw[i];
            int a=color[nb[i][0]],b=color[nb[i][1]];
            // Equal internal neighbours require a different exterior colour;
            // different ones require the exterior colour to repeat one of them.
            mask[i]=(a==b?(((1<<q)-1) ^ (1<<a)):((1<<a)|(1<<b))) & ~(1<<color[i]);
        }
        for(int a=mask[0];a;a&=a-1) {
            int i0=base+__builtin_ctz(unsigned(a))*pw[4];
            for(int b=mask[1];b;b&=b-1) {
                int i1=i0+__builtin_ctz(unsigned(b))*pw[5];
                for(int c=mask[2];c;c&=c-1) {
                    int i2=i1+__builtin_ctz(unsigned(c))*pw[6];
                    for(int d=mask[3];d;d&=d-1) {
                        int id=lut[i2+__builtin_ctz(unsigned(d))*pw[7]];
                        if(id<0) abort();
                        sig[id>>3]|=1u<<(id&7);
                    }
                }
            }
        }
    }
    void visit(int i,int used) {
        if(i==n) {emit();return;}
        int can=(1<<min(q,used+1))-1;
        for(int u:prior[i]) can&=~(1<<color[u]);
        for(auto ab:tests[i]) {
            int a=color[ab.first], b=color[ab.second];
            if(a==b) can&=~(1<<a); else can&=(1<<a)|(1<<b);
        }
        for(;can;can&=can-1) {
            int c=__builtin_ctz(unsigned(can));color[ord[i]]=c;
            visit(i+1,max(used,c+1));
        }
    }
};
int main(int argc,char**argv){
    string dir=argv[1]; int q=stoi(argv[2]),m=stoi(argv[3]),k=1;
    for(int i=0;i<8;i++) k*=q;
    vector<int32_t> lut(k);
    ifstream in(dir+"/lut"+to_string(q),ios::binary);
    if(!in.read(reinterpret_cast<char*>(lut.data()),k*sizeof(int32_t))) return 2;
    ofstream out(dir+"/sig"+to_string(q),ios::binary);
    int n,cnt=0;long long leaves=0;
    while(cin>>n) {
        Search s(q,n,lut,m);
        for(int i=0;i<n;i++) cin>>s.adj[i];
        s.setup();s.visit(0,0);leaves+=s.leaves;cnt++;
        out.write(reinterpret_cast<char*>(s.sig.data()),s.sig.size());
    }
    cout<<"q="<<q<<" fragments="<<cnt<<" internal partition leaves="<<leaves<<endl;
    return !out;
}
'''
exe = W/"transfer-enum"
subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],
               input=src, text=True, check=True)
data = "".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F)
sigs = {}
for q in (4,5):
    t = time.monotonic()
    p = subprocess.run([str(exe),str(W),str(q),str(len(patterns[q]))],input=data,
                       text=True,check=True,capture_output=True,timeout=110)
    width = (len(patterns[q])+7)//8
    raw = (W/f"sig{q}").read_bytes()
    assert len(raw) == len(F)*width
    sigs[q] = [int.from_bytes(raw[i:i+width],"little") for i in range(0,len(raw),width)]
    sizes = [s.bit_count() for s in sigs[q]]
    print(p.stdout.strip(), "boundary orbits",len(patterns[q]),"canonical-order signatures",
          len(set(sigs[q])),"empty",sizes.count(0),"nonempty size range",
          (min(x for x in sizes if x),max(sizes)),"seconds",round(time.monotonic()-t,2))

# Independent literal check on the square, trying fully labelled colourings.
for q in (4,5):
    f=F[0]
    assert len(f)==4
    ids={t:i for i,t in enumerate(patterns[q])}
    a=0
    for p in product(range(q),repeat=4):
        nb=[[p[j] for j in range(4) if (f[i]>>j)&1] for i in range(4)]
        if any(p[i] in nb[i] for i in range(4)):
            continue
        for e in product(range(q),repeat=4):
            if all(p[i]!=e[i] and len(set(nb[i]+[e[i]]))==2 for i in range(4)):
                a |= 1<<ids[canonical(p+e)]
    assert a==sigs[q][0]
proj = {j:i for i,t in enumerate(patterns[4]) for j in [patterns[5].index(t)]}
assert all(all(not(s4>>i&1) or (s5>>j&1) for j,i in proj.items())
           for s4,s5 in zip(sigs[4],sigs[5]))
print("Empty at four but feasible at five:",sum(a==0 and b!=0 for a,b in zip(sigs[4],sigs[5])))
print("Distinct canonical-order pairs:",len(set(zip(sigs[4],sigs[5]))))
```

