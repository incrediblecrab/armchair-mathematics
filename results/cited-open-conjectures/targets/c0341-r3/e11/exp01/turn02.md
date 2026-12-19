```python
import shutil, subprocess, tempfile
from pathlib import Path
from itertools import permutations
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
from math import lcm

# Distinguish cuts staying in the positive-label library from cuts requiring
# zero-edge contraction. The first run allowed the latter.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,5>;
constexpr int n=5,Q=6,g=13;
struct T{bool ok;U cuts;};
int powq(int m){int x=1;while(m--)x*=Q;return x;}
bool valid(V p,int m,int G){
    int e=0,o=999;
    for(int i=0;i<m;i++){
        int a=2*p[i],b=G-a;
        if(p[i]<1||b<1)return false;
        int E=min(e+a,o+b),O=min(o+a,e+b);
        e=E;o=O;
    }
    return o>=G;
}
vector<T> table(vector<int> cyc){
    int m=cyc.size();
    vector<T> t(powq(m));
    for(int h=0;h<(int)t.size();h++){
        int x=h;V p{};
        for(int i=0;i<m;i++){p[i]=1+x%Q;x/=Q;}
        bool ok=valid(p,m,g); U mask=0;
        if(ok)for(int c=0;c<64;c++){
            V s=p;
            for(int i=0;i<m;i++)
                s[i]-=((2*c>>cyc[i])^(2*c>>cyc[(i+1)%m]))&1;
            if(valid(s,m,g-2))mask|=U(1)<<c;
        }
        t[h]={ok,mask};
    }
    return t;
}
string rep(const V&r,const V&a,const V&b,bool only){
    string best(16,'9');
    for(int t=0;t<n;t++)for(int d:{-1,1})for(int sw=0;sw<(only?1:2);sw++){
        string z;
        for(int i=0;i<n;i++)z+=char('0'+r[(t+d*i+(d<0?-1:0)+10)%n]);
        if(!only)for(int j=0;j<2;j++)for(int i=0;i<n;i++)
            z+=char('0'+((sw^j)?b:a)[(t+d*i+10)%n]);
        best=min(best,z);
    }
    return best;
}
struct Star{int id;U up,dn;V pre,suf;};
int main(){
    vector<vector<T>> A,B,D;
    vector<pair<int,int>> diag;
    auto R=table({0,1,2,3,4});
    for(int i=0;i<n;i++){
        A.push_back(table({i,(i+1)%n,5}));B.push_back(table({i,(i+1)%n,6}));
        for(int j=i+2;j<n;j++)if(!(i==0&&j==4)){
            diag.push_back({i,j});D.push_back(table({i,5,j,6}));
        }
    }
    vector<V> words(R.size());
    for(int id=0;id<(int)words.size();id++){
        int x=id;for(int &v:words[id]){v=1+x%Q;x/=Q;}
    }
    set<string> irr;
    for(int id=0;id<(int)words.size();id++){
        const V&r=words[id];string plain;for(int v:r)plain+=char('0'+v);
        if(!R[id].ok||plain!=rep(r,r,r,true))continue;
        vector<Star> stars;
        for(int j=0;j<(int)words.size();j++){
            const V&s=words[j];Star w{};w.id=j;w.up=w.dn=R[id].cuts;
            bool ok=true;
            for(int i=0;i<n;i++){
                int h=r[i]-1+Q*((s[(i+1)%n]-1)+Q*(s[i]-1));
                if(!A[i][h].ok){ok=false;break;}
                w.up&=A[i][h].cuts;w.dn&=B[i][h].cuts;
            }
            if(!ok)continue;
            for(int l=0;l<(int)diag.size();l++){
                auto [u,v]=diag[l];w.pre[l]=s[u]-1+Q*(s[v]-1);
                w.suf[l]=Q*Q*((s[v]-1)+Q*(s[u]-1));
            }
            stars.push_back(w);
        }
        for(int i=0;i<(int)stars.size();i++)for(int j=i;j<(int)stars.size();j++){
            const auto &a=stars[i],&b=stars[j];
            U cuts=a.up&b.dn;bool ok=true;
            for(int l=0;l<(int)diag.size();l++){
                const auto &e=D[l][a.pre[l]+b.suf[l]];
                if(!e.ok){ok=false;break;}
                cuts&=e.cuts;
            }
            if(ok&&!cuts)irr.insert(rep(r,words[a.id],words[b.id],false));
        }
    }
    for(auto &s:irr)cout<<s<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    f=Path(td)/"census.cpp"
    f.write_text(src)
    exe=str(Path(td)/"census")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    lib=subprocess.check_output([exe],text=True,timeout=240).split()
print("positive-residual irreducible orbits:",len(lib),flush=True)
if not (0<len(lib)<=100):
    print("first profiles",lib[:50])
else:
    print("profiles:",*lib,flush=True)
    E=[(i,(i+1)%5) for i in range(5)]+[(j,i) for j in (5,6) for i in range(5)]
    faces=[(j,i,(i+1)%5) for j in (5,6) for i in range(5)]
    # One common eight-atom law per isomorphism type of labeled triangle.
    # With total and singleton marginals fixed, the three pairwise
    # intersections and the triple intersection determine all eight atoms.
    # Index pair moments by (face type, opposite edge label), enforcing
    # symmetry only for equal labels within a face.
    keys={}
    I,J,V=[],[],[]
    rhs=[]
    bounds=[(0,None)]*(128*len(lib))
    def row(cols,vals,b):
        I.extend([len(rhs)]*len(cols)); J.extend(cols); V.extend(vals); rhs.append(b)
    def variable(key,lo,hi):
        if key not in keys:
            keys[key]=len(bounds);bounds.append((lo,hi))
        return keys[key]
    def moments(vs):
        m=sum(1<<v for v in vs)
        return [s for s in range(128) if s&m==m]
    for h,s in enumerate(lib):
        labels={frozenset(e):int(q) for e,q in zip(E,s)}
        for vs,b in [((),11)]+[((i,),5) for i in range(7)]:
            cols=[128*h+m for m in moments(vs)];row(cols,[1]*len(cols),b)
        for f in faces:
            pairs=[(f[i],f[(i+1)%3]) for i in range(3)]
            qs=[labels[frozenset(e)] for e in pairs]; typ=tuple(sorted(qs))
            for vs,q in zip(pairs+[f],qs+[0]):
                col=variable((typ,q),max(0,5-q) if q else 0,min(5,6-q) if q else 5)
                cols=[128*h+m for m in moments(vs)]
                row(cols+[col],[1]*len(cols)+[-1],0)
    A=coo_matrix((V,(I,J)),shape=(len(rhs),len(bounds))).tocsr()
    res=linprog(np.zeros(len(bounds)),A_eq=A,b_eq=rhs,bounds=bounds,method="highs")
    print("simultaneous face-law LP:",res.message,"face types",len(set(t for t,q in keys)),flush=True)
    if res.success:
        for cap in (24,120,2520,100000,100000000):
            x=[Fraction(float(z)).limit_denominator(cap) for z in res.x]
            if not all(z>=lo and (hi is None or z<=hi) for z,(lo,hi) in zip(x,bounds)):
                continue
            if all(sum((x[c]*int(v) for c,v in zip(A.indices[a:b],A.data[a:b]) if x[c]),Fraction())==y
                   for a,b,y in zip(A.indptr,A.indptr[1:],rhs)):
                den=lcm(*(z.denominator for z in x))
                print("EXACT simultaneous certificate: denominator",den,"nonzero block masses",
                      sum(bool(z) for z in x[:128*len(lib)]))
                print("common moments (type: label/intersection; 0=triple)")
                for t in sorted(set(t for t,q in keys)):
                    print(t,[(q,str(x[keys[t,q]])) for q in sorted({0,*t})])
                break
        else:
            print("numerical witness only; needs exact reconstruction")
```
