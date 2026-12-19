```python
from pathlib import Path
from tempfile import mkdtemp
from collections import deque
from itertools import combinations, product
from math import gcd
import subprocess
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

work = Path(mkdtemp(prefix="mathieu_classes_", dir="."))
print("class computation workspace", work.resolve(), flush=True)
I = tuple(range(24))
E = np.eye(24, dtype=np.int16)
v = np.ones(24, dtype=np.int16); v[23] = -3
w = np.ones(24, dtype=np.int16); w[23] = 5
parents = {"HS":[w,np.roll(w,1)], "McL":[w,np.roll(v,1)], "Co2":[v], "Co3":[w]}
orders = {"HS":44352000,"McL":898128000,"Co2":42305421312000,"Co3":495766656000}
prior = {"HS":"87ncl80s","McL":"s59jhf79","Co2":"m2nyua03","Co3":"j7cjbgga"}
data = {}
for name, suffix in prior.items():
    p = Path(f"mathieu_{name}_{suffix}.npz")
    if p.is_file():
        with np.load(p, allow_pickle=False) as z:
            data[name] = (z["X"], z["gens"])

if len(data) < 4:
    C = [0]
    poly = sum(1<<i for i in [0,1,5,6,7,9,11])
    for j in range(12): C += [u^(poly<<j) for u in C]
    C = [u|((u.bit_count()%2)<<23) for u in C]
    O = [u for u in C if u.bit_count()==8]
    def bits(u): return [i for i in I if u>>i&1]
    def trans(o):
        J=bits(((1<<24)-1)^o); lab={i:0 for i in J}; k=0
        for u in C:
            if u&o: continue
            h={i:x|(((u>>i)&1)<<k) for i,x in lab.items()}
            if len(set(h.values()))==2**(k+1):
                lab=h; k+=1
                if k==4: break
        inv={x:i for i,x in lab.items()}
        return tuple(inv[lab[i]^1] if i in lab else i for i in I)
    c=tuple((i+1)%23 if i<23 else i for i in I)
    t=trans(next(o for o in O if o>>23)); t2=trans(next(o for o in O if not o>>23))
    H23=PermutationGroup(Permutation(c),Permutation(t)); H22=H23.stabilizer(0)
    T={t}; todo=deque([t])
    gg=[(q,tuple(np.argsort(q))) for q in (c,t,t2)]
    while todo:
        h=todo.popleft()
        for q,qi in gg:
            k=tuple(q[h[qi[i]]] for i in I)
            if k not in T: T.add(k); todo.append(k)
    T=sorted(T)
    sign=np.array([[1-2*((u>>i)&1) for i in I] for u in C],dtype=np.int8)
    X=[]
    for i,j in combinations(I,2):
        for a,b in product((-4,4),repeat=2):
            z=np.zeros(24,dtype=np.int8); z[i]=a; z[j]=b; X.append(z)
    sg=np.array([p for p in product((-2,2),repeat=8) if sum(p)%8==0],dtype=np.int8)
    for o in O:
        z=np.zeros((len(sg),24),dtype=np.int8); z[:,bits(o)]=sg; X.extend(z)
    for i in I:
        z=sign.copy(); z[:,i]*=-3; X.extend(z)
    X=np.asarray(X,dtype=np.int8)
    rng=np.random.default_rng(224)
    pats={"HS":[-24,-24],"McL":[-24,-16],"Co2":[-16],"Co3":[-24]}
    for name,vs in parents.items():
        V=np.stack(vs); Y=X[np.all(X@V.T==pats[name],axis=1)]
        pos={r.tobytes():j for j,r in enumerate(Y)}
        def act(mat):
            z=Y.astype(np.int16)@mat
            assert np.all(z%4==0)
            return np.array([pos[r.tobytes()] for r in (z//4).astype(np.int8)])
        H=H22 if len(vs)==2 else H23
        gs=[act(4*E[np.array(q.array_form)]) for q in H.generators]
        done=False
        for attempt in range(100):
            tet=sum(1<<int(i) for i in rng.choice(24,4,replace=False))
            blocks=[bits(tet)]+[bits(o^tet) for o in O if o&tet==tet]
            R=2*E.copy()
            for B in blocks: R[np.ix_(B,B)]-=1
            R[blocks[0],:]*=-1
            A=sign[rng.choice([i for i,u in enumerate(C) if (tet&u).bit_count()%2])]
            K=A[:,None]*R; U=V@K
            mask=sum(1<<i for i in I if any(U[:,i]))
            signs={u&mask:u for u in C}
            typ=[tuple(U[:,i]) for i in I]
            color=[min(z,tuple(-x for x in z)) for z in typ]
            for j in rng.permutation(len(T)):
                q=T[j]
                if any(color[q[i]]!=color[i] for i in I): continue
                need=sum(1<<i for i in I if typ[q[i]]!=typ[i])
                if need not in signs: continue
                mat=(K@(sign[C.index(signs[need])][:,None]*E[list(q)]))@K.T
                if np.count_nonzero(mat)==24: continue
                new=act(mat)
                size=int(PermutationGroup([Permutation(g.tolist()) for g in gs+[new]]).order())
                assert orders[name]%size==0
                if size>int(H.order()): gs.append(new)
                if size==orders[name]: done=True; break
            if done: break
        assert done
        data[name]=Y,np.stack(gs)

def perm(*rs):
    a=list(I)
    for r in rs:
        for i,j in zip(r,r[1:]+r[:1]): a[i]=j
    return np.array(a)
def pw(a,k):
    b=np.arange(24)
    for _ in range(k): b=a[b]
    return b
a4=perm([1,2,20,14],[3,7,11,15],[4,12],[5,18],[6,17,8,19],[10,13,22,21])
a6=perm([1,7,8,11,9,22],[2,5,17],[3,14,21,16,15,19],[4,10],[6,12,20],[13,18])
a8=perm([1,10,16,15],[2,5],[3,20,8,22,4,17,7,13],[6,21,19,14,12,18,9,11])
A=[a4,a6,a8,pw(a4,2),pw(a6,2),pw(a8,2),
   perm([1,14,16,2,22,19,3],[4,13,20,11,6,21,9],[5,12,15,10,18,8,17]),
   perm([1,15,22,4,14],[2,3,20,18,16],[5,6,12,8,21],[7,19,17,11,10]),
   perm([1,17,5,4,18,15,12,3,7,16,10],[2,11,22,19,9,21,20,14,13,8,6])]
b8=perm([0,10,12,15,11,21,19,20],[1,14,18,8,9,3,22,17],[2,5,16,6],[4,13])
b14=perm([0,17],[1,7,3,8,14,21,2,20,10,4,5,22,12,15],[6,13,11,19,18,9,16])
b15=perm([0,18,21,5,20],[1,11,6,7,14,4,10,22,8,3,13,19,9,2,12],[15,16,17])
B=[b8,b14,b15,pw(b8,2),pw(b8,4),pw(b14,2),pw(b15,3),pw(b15,5),
   perm([0,15,9,13,4,14,8,22,17,20,12],[1,19,16,5,18,6,7,10,21,11,2]),
   perm([0,6,5,12,4,9,22,21,14,20,1,18,2,3,16,11,7,19,10,8,13,17,15]),
   perm([0,1,19,6,10,16],[2,17],[4,13,22,7,15,9],[5,20,18],[8,11],[12,21,14])]

# Exact stabilizer-chain conjugacy and centralizers. The Gram fingerprints
# only reject possibilities; every accepted transporter is checked pointwise.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using P=vector<uint16_t>; using U=uint64_t; using N=long long;
int n,nb,ns,nh; N group,mass=1; FILE* fp;
template<class T> void rd(T* p,int k){if(fread(p,sizeof(T),k,fp)!=(size_t)k)abort();}
P id,sol; vector<int> base; vector<P> strong,hs,orb; vector<vector<P>> tr;
vector<unsigned char> gram; mt19937 rng(224); int image[100];
int dot(int i,int j){return gram[i*n+j];}
P mul(const P&a,const P&b){P v(n);for(int i=0;i<n;i++)v[i]=a[b[i]];return v;}
P inv(const P&a){P v(n);for(int i=0;i<n;i++)v[a[i]]=i;return v;}
P readp(){P a(n);rd(a.data(),n);return a;}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
U upd(U a,U b){return (a^b)*1099511628211ULL;}
int order(const P&a){vector<bool>s(n);int m=1;for(int i=0;i<n;i++)if(!s[i]){
 int j=i,k=0;do{s[j]=1;j=a[j];k++;}while(j!=i);m=lcm(m,k);}return m;}
U cheap(const P&a){U h=0;vector<bool>s(n);for(int i=0;i<n;i++)if(!s[i]){
 int j=i,k=0;do{s[j]=1;j=a[j];k++;}while(j!=i);
 do{h+=mix(256*k+dot(j,a[j]));j=a[j];}while(j!=i);}return h;}
struct Spec{
 P a; vector<U> col,hist; vector<P> cy; int o; N z=0;bool hit;
 Spec(P g,bool ht):o(order(g)),hit(ht){
  vector<U> raw(n); map<U,vector<int>> by;
  for(int i=0;i<n;i++){U h=1;int j=i;do{h=upd(h,1+dot(i,j));j=g[j];}while(j!=i);raw[i]=h;by[h].push_back(i);}
  vector<pair<int,U>> keys;for(auto &e:by)keys.push_back({(int)e.second.size(),e.first});
  sort(keys.begin(),keys.end());col=raw;int budget=120;
  for(auto [k,h]:keys){if(k>budget)break;budget-=k;
   for(int i=0;i<n;i++){U s=0;for(int j:by[h])s+=mix(1+dot(i,j));col[i]=upd(col[i],s);}}
  hist=col;sort(hist.begin(),hist.end());
  P t=id;vector<int> anchors;
  for(int d=0;d<nb;d++){
   map<U,int> freq;vector<U> sig;
   for(int j:orb[d]){int i=t[j];U h=col[i];for(int k:anchors)h=upd(h,1+dot(i,k));sig.push_back(h);freq[h]++;}
   int best=0;for(int j=1;j<(int)sig.size();j++)if(make_pair(freq[sig[j]],sig[j])<make_pair(freq[sig[best]],sig[best]))best=j;
   int q=orb[d][best],i=t[q],j=i;
   do{anchors.push_back(j);j=g[j];}while(j!=i);
   t=mul(t,tr[d][q]);
  }
  a=mul(inv(t),mul(g,t));auto cols=col;for(int i=0;i<n;i++)col[i]=cols[t[i]];
  for(int p:base){P r;int j=p;do{r.push_back(j);j=a[j];}while(j!=p);cy.push_back(r);}
 }
};
bool good(const Spec&A,const Spec&B,int d,int q){
 int p=base[d];if(A.col[p]!=B.col[q])return false;
 for(int k=0;k<d;k++){int j=image[k];for(int i:A.cy[k]){
  if(dot(p,i)!=dot(q,j))return false;j=B.a[j];}}
 return true;
}
bool walk(const Spec&A,const Spec&B,int d,const P&t){
 if(d==nb){for(int i=0;i<n;i++)if(t[A.a[i]]!=B.a[t[i]])return false;sol=t;return true;}
 for(int j:orb[d]){int q=t[j];if(!good(A,B,d,q))continue;image[d]=q;
  if(walk(A,B,d+1,mul(t,tr[d][j])))return true;}
 return false;
}
N central(const Spec&A){
 vector<P> gens;N z=1;
 for(int d=nb-1;d>=0;d--){
  int p=base[d];vector<bool> seen(n);P open={(uint16_t)p};seen[p]=1;
  for(int q:orb[d]){
   if(seen[q])continue;
   for(int j=0;j<d;j++)image[j]=base[j];
   if(!good(A,A,d,q))continue;image[d]=q;
   if(walk(A,A,d+1,tr[d][q])){
    gens.push_back(sol);
    for(int j=0;j<(int)open.size();j++)for(auto&g:gens){
     int k=g[open[j]];if(!seen[k]){seen[k]=1;open.push_back(k);}}
    assert(seen[q]);
   }
  }
  z*=open.size();
 }return z;
}
vector<Spec> classes;map<U,vector<int>> lookup;set<U> tried;set<int> shared={1};
void add(const P&a,bool hit){
 U key=cheap(a);Spec A(a,hit);
 for(int j:lookup[key]){auto&B=classes[j];
  if(A.hist==B.hist && walk(A,B,0,id)){if(hit)B.hit=true;return;}}
 A.z=central(A);assert(A.z>0&&group%A.z==0);
 mass+=group/A.z;assert(mass<=group);
 cout<<"class "<<A.o<<" "<<A.z<<" "<<hit<<" remaining "<<group-mass<<endl;
 lookup[key].push_back(classes.size());classes.push_back(move(A));
}
void powers(const P&a,bool hit,bool strict){
 int o=order(a);vector<P> pow={id};for(int i=1;i<o;i++)pow.push_back(mul(a,pow.back()));
 for(int d=1;d<o;d++)if(o%d==0){
  if(hit)shared.insert(o/d);U key=cheap(pow[d]);
  if(!tried.insert(key).second&&!strict&&!hit)continue;
  for(int k=1;k<o/d;k++)if(gcd(k,o/d)==1){tried.insert(cheap(pow[k*d]));add(pow[k*d],hit);}
 }
}
int main(int argc,char**argv){
 fp=fopen(argv[1],"rb");group=stoll(argv[2]);rd(&n,1);rd(&nb,1);rd(&ns,1);rd(&nh,1);
 id.resize(n);iota(id.begin(),id.end(),0);base.resize(nb);rd(base.data(),nb);
 gram.resize(n*n);rd(gram.data(),n*n);for(int i=0;i<ns;i++)strong.push_back(readp());for(int i=0;i<nh;i++)hs.push_back(readp());fclose(fp);
 N sz=1;for(int d=0;d<nb;d++){
  int p=base[d];P b={(uint16_t)p};vector<P> t(n);t[p]=id;
  for(int j=0;j<(int)b.size();j++)for(auto&g:strong){bool valid=true;
   for(int k=0;k<d;k++)if(g[base[k]]!=base[k])valid=false;
   if(!valid)continue;int q=g[b[j]];if(t[q].empty()){t[q]=mul(g,t[b[j]]);b.push_back(q);}}
  sz*=b.size();orb.push_back(move(b));tr.push_back(move(t));
 }assert(sz==group);
 for(auto &a:hs)powers(a,true,false);
 for(int draw=1;mass<group;draw++){
  P t=id;for(int d=0;d<nb;d++){int q=orb[d][rng()%orb[d].size()];t=mul(t,tr[d][q]);}
  powers(t,false,draw%75==0);
 }
 N L=0,S=0;map<pair<int,N>,int> absent,miss;
 for(auto&A:classes)if(!A.hit){
  if(shared.count(A.o)){S+=group/A.z;miss[{A.o,A.z}]++;}
  else{L+=group/A.z;absent[{A.o,A.z}]++;}}
 cout<<"ABSENT ";for(auto [k,m]:absent)cout<<k.first<<":"<<k.second<<"x"<<m<<" ";cout<<endl;
 cout<<"SHARED_MISSED ";for(auto [k,m]:miss)cout<<k.first<<":"<<k.second<<"x"<<m<<" ";cout<<endl;
 cout<<"EXACT classes="<<1+classes.size()<<" L="<<L<<" S="<<S<<" D="<<L+S<<" margin="<<325*(L+S)-89*group<<endl;
}
'''
src=work/"classes.cpp"; src.write_text(cpp)
exe=(work/"classes").resolve()
subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
for name in ["HS","McL","Co3","Co2"]:
    Y,gs=data[name]; pos={r.tobytes():i for i,r in enumerate(Y)}
    h=[np.array([pos[r.tobytes()] for r in Y[:,np.argsort(q)]]) for q in
       (A if name in ("HS","McL") else B)]
    if name in ("Co2","Co3"):
        V=parents[name][0]
        mate=np.array([pos[r.tobytes()] for r in (-Y-V).astype(Y.dtype)])
        lo=np.minimum(np.arange(len(Y)),mate); sel=np.unique(lo)
        ren=np.searchsorted(sel,lo)
        gs=[ren[g[sel]] for g in gs]; h=[ren[g[sel]] for g in h]
        Z=2*Y[sel].astype(np.int16)+V
        gram=np.abs(Z@Z.T)
    else:
        Z=Y.astype(np.int16); gram=Z@Z.T
    gram=np.ascontiguousarray(gram,dtype=np.uint8)
    G=PermutationGroup([Permutation(g.tolist()) for g in gs])
    assert G.order()==orders[name]
    inp=work/(name+".bin")
    with inp.open("wb") as f:
        np.array([len(Z),len(G.base),len(G.strong_gens),len(h)],np.int32).tofile(f)
        np.array(G.base,np.int32).tofile(f);gram.tofile(f)
        for g in G.strong_gens: np.array(g.array_form,np.uint16).tofile(f)
        for q in h: np.array(q,np.uint16).tofile(f)
    print("BEGIN",name,"input",inp.resolve(),flush=True)
    try:
        run=subprocess.run([str(exe),str(inp),str(orders[name])],capture_output=True,
                           timeout={"HS":15,"McL":20,"Co3":40,"Co2":125}[name])
        print(run.stdout.decode(),run.stderr.decode(),"exit",run.returncode,flush=True)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),"TIME LIMIT",name,flush=True)
```
