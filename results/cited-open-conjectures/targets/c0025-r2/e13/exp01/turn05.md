```python
import itertools, subprocess, shutil, tempfile
from pathlib import Path
from collections import deque
import numpy as np

def orbit(gs, a):
    seen, q = {a}, deque([a])
    while q:
        i = q.popleft()
        for g in gs:
            j = int(g[i])
            if j not in seen:
                seen.add(j)
                q.append(j)
    return sorted(seen)

def set_action(gs, S, limit):
    rows = [np.array(sorted(S), np.int16)]
    keys = {rows[0].tobytes(): 0}
    out = []
    for row in rows:
        a = []
        for g in gs:
            u = np.sort(g[row])
            k = u.tobytes()
            if k not in keys:
                keys[k] = len(rows)
                rows.append(u)
                assert len(rows) <= limit
            a.append(keys[k])
        out.append(a)
    assert len(rows) == limit
    return np.array(rows), np.array(out, np.int16).T.copy()

I = np.eye(7, dtype=int)
B = 2*I.copy()
for i,j in [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)]:
    B[i,j] = B[j,i] = -1
V = np.array([v for v in itertools.product(range(3),repeat=7)
              if next((a for a in v if a),0)==1])
V = V[np.sum((V@B)*V,axis=1)%3==2]
idx = {tuple(v):i for i,v in enumerate(V)}
def refl(r):
    U = (V - ((V@B@r)[:,None])*r)%3
    U = U*U[np.arange(len(U)),(U!=0).argmax(axis=1),None]%3
    return np.array([idx[tuple(v)] for v in U],np.int16)
w = [refl(r) for r in I]
roots = orbit(w,idx[tuple(I[0])])
rr = list(I)+[V[next(i for i in range(351) if i not in roots)]]
h = np.array([refl(r) for r in rr])
systems, act = set_action(h,roots,3159)
P = np.concatenate((h,351+act),axis=1)
ix = {s.tobytes():i+351 for i,s in enumerate(systems)}
x = np.full(3510,-1,np.int16)
x[351] = 351
for i in range(351):
    if i in roots:
        x[i] = i
    else:
        j = ix[np.sort(refl(V[i])[roots]).tobytes()]
        x[i],x[j] = j,i
free = set(np.flatnonzero(x<0))
opts, obs = [], []
while free:
    o = orbit(P[:7],min(free))
    free.difference_update(o)
    obs.append(o)
    where = {v:i for i,v in enumerate(o)}
    A = np.empty((len(o),len(o)),np.int16)
    A[0] = o
    q, seen = deque([0]), {0}
    ok = np.ones(len(o),bool)
    while q:
        i = q.popleft()
        for k,g in enumerate(P[:7]):
            j = where[g[o[i]]]
            a = g[A[i]]
            if j not in seen:
                A[j] = a
                seen.add(j)
                q.append(j)
            else:
                ok &= A[j]==a
    opts.append([A[:,i].copy() for i in np.flatnonzero(ok)])
ids = np.arange(3510)
sol = []
for choice in itertools.product(*opts):
    for o,m in zip(obs,choice): x[o] = m
    if (np.array_equal(x[x],ids) and np.count_nonzero(x==ids)==694 and
        np.array_equal(x[P[7][x]],P[7][x[P[7]]])):
        sol.append(x.copy())
assert len(sol)==1
P = np.vstack((P,sol[0]))
sets,Q = set_action(P,range(351),14080)
genids = [idx[tuple(r)] for r in rr]+[351]
print("Rebuilt transpositions and oriented coset orbit.",flush=True)

# For an element p, find transporters of p to p' on the Fischer space.
# A partial conjugator sending marked transpositions b_i to c_i must
# intertwine conjugation by b_i with conjugation by c_i, and p with p'.
# Close each partial bijection under these operations. At a complete
# bijection check all generators, and preservation of the chosen coset
# orbit (this rejects outer automorphisms). Count a centralizer by an
# orbit-stabilizer chain, testing existence only on its nonidentity branches.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint16_t; using V=vector<U>; using L=long long;
using K=uint64_t; using C=vector<K>;
const int n=3510, q=14080; const L G=64561751654400LL, D=25508011164480LL;
vector<V> T(n),F(n),adj(n); V pg[9],qg[9],gid(9),seq;
unordered_set<string> cosets;
auto st=chrono::steady_clock::now();
double tm(){return chrono::duration<double>(chrono::steady_clock::now()-st).count();}
K mix(K x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
uint32_t rng=0x9abe671u;
uint32_t rd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
V id(int N){V p(N);iota(p.begin(),p.end(),0);return p;}
V mul(const V&a,const V&b){V r(b.size());for(int i=0;i<(int)b.size();i++)r[i]=a[b[i]];return r;}
V pw(V a,int e){V r=id(a.size());while(e){if(e&1)r=mul(a,r);e/=2;if(e)a=mul(a,a);}return r;}
vector<int> cycles(const V&p){
 vector<char>s(p.size());vector<int>h(1);
 for(int i=0;i<(int)p.size();i++)if(!s[i]){
   int j=i,d=0;do{s[j]=1;j=p[j];d++;}while(j!=i);
   if((int)h.size()<=d)h.resize(d+1);h[d]++;
 }return h;
}
vector<int> typ(const vector<int>&h,int e){
 vector<int>v(h.size());for(int i=1;i<(int)h.size();i++)if(h[i]){
   int d=gcd(i,e);v[i/d]+=h[i]*d;
 }while(!v.back())v.pop_back();return v;
}
C colors(const V&p,int order){
 C a(n),b(n),weight(n);
 for(int i=0;i<n;i++){
   K h=1;int j=i;do{j=p[j];h=h*131+1+(T[i][j]==j);}while(j!=i);
   a[i]=mix(h);
 }
 for(int z=0;z<3;z++){
   for(int i=0;i<n;i++)weight[i]=mix(a[i]+z);
   for(int i=0;i<n;i++){
     K h=0;for(U j:adj[i])h+=weight[j];
     b[i]=mix(a[i])^mix(h);
   }a.swap(b);
 }return a;
}
struct Op{short k,i,j,add;};
struct Step{int v;V anchors;vector<Op>ops;};
struct Cl{V p; C c; K hash;vector<Step>s; L cent;};
K bag(const C&a){K h=0;for(K k:a)h+=mix(k);return h;}
void chain(Cl&a){
 V fixed,base;vector<char>marked(n);
 while((int)fixed.size()<n){
   Step s;int l=base.size(),old=fixed.size(),na=min(old,64);
   for(int j=0;j<na;j++)s.anchors.push_back(fixed[j*old/na]);
   unordered_map<K,int>cnt;C tags(n);
   for(int i=0;i<n;i++)if(!marked[i]){
     K h=a.c[i];for(U j:s.anchors)h=131*h+1+(T[j][i]==i);
     tags[i]=h;cnt[h]++;
   }
   int best=n+1,v=-1;
   for(int i=0;i<n;i++)if(!marked[i]&&cnt[tags[i]]<best){
     v=i;best=cnt[tags[i]];
   }
   s.v=v;fixed.push_back(v);base.push_back(v);marked[v]=1;
   auto op=[&](int k,int i){
     int j=(k<0?a.p[i]:T[base[k]][i]);int add=!marked[j];
     if(add){marked[j]=1;fixed.push_back(j);}
     s.ops.push_back({short(k),short(i),short(j),short(add)});
   };
   for(int t=0;t<old;t++)op(l,fixed[t]);
   for(int t=old;t<(int)fixed.size();t++){
     op(-1,fixed[t]);for(int k=0;k<=l;k++)op(k,fixed[t]);
   }a.s.push_back(move(s));
 }
}
struct Timed{};
struct Test{
 const Cl&a;const V&b;const C&c; double deadline;
 vector<short>m,inv;V log,base;long nodes=0;
 Test(const Cl&A,const V&B,const C&C_,double d):a(A),b(B),c(C_),deadline(d),m(n,-1),inv(n,-1){}
 bool legal(){
   for(int i=0;i<n;i++)if(b[m[i]]!=m[a.p[i]])return false;
   for(int k=0;k<9;k++)for(int i=0;i<n;i++)
     if(m[pg[k][i]]!=T[m[gid[k]]][m[i]])return false;
   V im(m.begin(),m.begin()+351);sort(im.begin(),im.end());
   return cosets.count(string((char*)im.data(),702));
 }
 void assign(int i,int w){m[i]=w;inv[w]=i;log.push_back(i);}
 L dfs(int d,bool count){
   if((++nodes%16)==0 && tm()>deadline)throw Timed{};
   if(d==(int)a.s.size())return count?1:legal();
   auto &s=a.s[d];int v=s.v;L mult=0,sub=0;
   for(int w=0;w<n;w++)if(inv[w]<0 && a.c[v]==c[w]){
     bool ok=true;
     for(U i:s.anchors)if((T[i][v]==v)!=(T[m[i]][w]==w)){ok=false;break;}
     if(!ok)continue;
     int mark=log.size();assign(v,w);base.push_back(w);
     for(const Op&o:s.ops){
       int z=(o.k<0?b[m[o.i]]:T[base[o.k]][m[o.i]]);
       if(o.add){
         if(inv[z]>=0||a.c[o.j]!=c[z]){ok=false;break;}
         assign(o.j,z);
       }else if(m[o.j]!=z){ok=false;break;}
     }
     L r=ok?dfs(d+1,count&&w==v):0;
     while((int)log.size()>mark){int j=log.back();log.pop_back();inv[m[j]]=-1;m[j]=-1;}
     base.pop_back();
     if(!count&&r)return 1;
     if(r){mult++;if(count&&w==v)sub=r;}
   }
   if(count)assert(sub>0);
   return mult*sub;
 }
};
struct Bucket{int seen=0; vector<Cl>cls;};
map<vector<int>,Bucket> buckets;
L mass=0;int nc=0,skips=0;
L analyze(Bucket&u,V p,int ord,L known,const V&word,int exponent,const vector<int>&hp){
 C c=colors(p,ord);K h=bag(c);
 for(auto &a:u.cls)if(a.hash==h){
   Test test(a,p,c,min(263.,tm()+(tm()<160?3.:9.)));
   if(test.dfs(0,false))return 0;
 }
 Cl a{move(p),move(c),h,{},known};chain(a);
 if(!known){Test t(a,a.p,a.c,min(263.,tm()+(tm()<160?4.:11.)));a.cent=t.dfs(0,true);}
 assert(a.cent>0&&G%a.cent==0);
 L cent=a.cent;mass+=G/cent;
 cout<<"class "<<++nc<<" order="<<ord<<" centralizer="<<cent<<" cycle3510=";
 for(int k=1;k<(int)hp.size();k++)if(hp[k])cout<<k<<":"<<hp[k]<<",";
 cout<<" word=";for(int v:word)cout<<v<<",";
 cout<<" exponent="<<exponent<<" remaining="<<D-mass<<endl;
 assert(mass<=D);
 u.cls.push_back(move(a));return cent;
}
int main(int argc,char**argv){
 ifstream f(argv[1],ios::binary);
 auto read=[&](V&v,int k){v.resize(k);f.read((char*)v.data(),2*k);};
 for(auto &g:pg)read(g,n);for(auto &g:qg)read(g,q);read(gid,9);
 for(int i=0;i<q;i++){V s;read(s,351);cosets.insert(string((char*)s.data(),702));}
 assert(f&&cosets.size()==q);
 seq={351};T[351]=pg[8];F[351]=qg[8];
 for(int t=0;t<(int)seq.size();t++){
   int i=seq[t];
   for(int k=0;k<9;k++){int j=pg[k][i];if(T[j].empty()){
     seq.push_back(j);T[j]=mul(pg[k],mul(T[i],pg[k]));F[j]=mul(qg[k],mul(F[i],qg[k]));
   }}
 }
 assert(seq.size()==n);
 for(int k=0;k<9;k++)assert(T[gid[k]]==pg[k]&&F[gid[k]]==qg[k]);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(T[i][j]==j)adj[i].push_back(j);
 for(auto &a:adj)assert(a.size()==694);
 int trials=0;
 for(;mass<D&&tm()<262;trials++){
   int len=3+rd()%11;V word,p=id(n),b=id(q);
   for(int k=0;k<len;k++){U j=rd()%n;word.push_back(j);p=mul(T[j],p);b=mul(F[j],b);}
   bool hit=false;for(int i=0;i<q;i++)if(b[i]==i){hit=true;break;}if(hit)continue;
   auto a0=cycles(p),a1=cycles(b);int o=1;
   for(int j=1;j<(int)a0.size();j++)if(a0[j])o=lcm(o,j);
   for(int e=1;e<o&&mass<D&&tm()<262;e++)if(o%e==0){
     auto h1=typ(a1,e);if(h1[1])continue;
     auto hp=typ(a0,e),key=hp;key.push_back(-1);key.insert(key.end(),h1.begin(),h1.end());
     auto &u=buckets[key];int seen=++u.seen;if(seen>4&&(seen&(seen-1)))continue;
     try{
       L cent=analyze(u,pw(p,e),o/e,0,word,e,hp);
       if(cent)for(int j=2;j<o/e&&mass<D&&tm()<262;j++)if(gcd(j,o/e)==1)
         analyze(u,pw(p,j*e),o/e,cent,word,j*e,hp);
     }catch(const Timed&){++skips;}
   }
 }
 cout<<"distinct zero classes="<<nc<<" certified class-size sum="<<mass<<" D="<<D
     <<" unaccounted="<<D-mass<<" trials="<<trials<<" deferred tests="<<skips<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory(prefix="fi22_transport_") as tmp:
        tmp = Path(tmp)
        (tmp/"classes.cc").write_text(cpp)
        with (tmp/"input").open("wb") as f:
            for a in [P,Q,np.array(genids),sets]:
                np.ascontiguousarray(a,np.uint16).tofile(f)
        subprocess.run([cc,"-std=c++17","-O3",str(tmp/"classes.cc"),"-o",str(tmp/"classes")],check=True)
        subprocess.run([str(tmp/"classes"),str(tmp/"input")],check=True,timeout=275)
else:
    print("C++ unavailable; the independent exact fixed-point histogram from turn 4 still determines D.")
```
