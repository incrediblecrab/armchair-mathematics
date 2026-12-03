```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import combinations as C, combinations_with_replacement as CR, permutations, islice
from collections import Counter
import ctypes as ct, time, subprocess, tempfile
from pathlib import Path
import numpy as np

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    idx={p:h for h,p in enumerate(cells)}
    edges=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1)) for i,j in cells]
    u=[0]*len(b); w=[-1]*(len(edges)+1)
    def dfs(h,lim):
        if h==len(edges): return 1
        up,rt=edges[h]; z=0
        for v in range(w[up]+1,w[rt]+1 if rt>=0 else len(b)):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; w[h]=v; z+=dfs(h+1,lim-z); u[v]-=1
            if z==lim: break
        return z
    return dfs(0,cap)
def abc(g):
    a,b,c=[tuple(sum(g[i+j:i+6]) for j in range(7)) for i in (0,6,12)]
    q,r=divmod(sum(a+b+c),7)
    return None if r else (a,b,tuple(q-x for x in c[::-1]))
def bits(t): return tuple(m>>j&1 for m in t for j in range(6))
def rev(m): return int(f"{m:06b}"[::-1],2)
def loss(m):
    u=[0]+[j+1 for j in range(6) if m>>j&1]+[7]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(u,u[1:]))
S=set(); sel=[]
for t in CR(range(1,64),3):
    if t>tuple(sorted(map(rev,t))): continue
    d=15-sum(map(loss,t)); k=sum(map(int.bit_count,t))
    if d==13 or (d==12 and (k==16 or t>(43,47,63))): sel.append((d,k,t))
    x=abc(bits(t))
    if x is not None and lr(*x)==4:
        S.update(permutations(t)); S.update(permutations(map(rev,t)))
S=np.array(sorted(S,key=lambda t:(sum(map(int.bit_count,t)),t)))
G=((S[:,:,None]>>np.arange(6))&1).reshape(-1,18)
H=[]
for r in range(1,7):
    sub=list(C(range(7),r))
    sh={u:tuple(v-i for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.append(np.array([val[i]+val[j]+val[tuple(6-v for v in h[::-1])] for i in sub for j in sub for h in sub
                       if sum(sh[h])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[h],2)==1]))
def setup(ids):
    k=len(ids); forms=[]
    for hh in H:
        A=hh[:,ids]
        if np.any(~A.any(axis=1)): return None
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        forms.extend(keep[:m])
    F=np.array(forms); F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    return np.ascontiguousarray(np.vstack((np.eye(k,dtype=int),F[np.argsort(F.sum(axis=1),kind="stable")])),dtype=np.int32)

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=int64_t; using U=uint64_t; using A=array<int,18>;
struct Ray { A v{}; vector<U> inc; };
extern "C" int rays(int k,int m,const int *F,int cap,int *out) {
 int blocks=(m+63)/64; vector<Ray> v(k);
 for(int a=0;a<k;a++){v[a].v[a]=1;v[a].inc.assign(blocks,0);v[a].inc[0]=((U(1)<<k)-1) ^ (U(1)<<a);}
 vector<U> common(blocks);
 for(int j=k;j<m && v.size();j++){
  int n=v.size(), active=(j+63)/64; vector<I> h(n); vector<int> pos,neg;
  for(int a=0;a<n;a++){
   for(int i=0;i<k;i++) h[a]+=I(F[j*k+i])*v[a].v[i];
   if(h[a]>0) pos.push_back(a); if(h[a]<0) neg.push_back(a);
  }
  if(!neg.empty()){
   vector<Ray> add;
   for(int a:pos) for(int b:neg){
    int count=0; for(int l=0;l<active;l++){common[l]=v[a].inc[l]&v[b].inc[l];count+=__builtin_popcountll(common[l]);}
    if(count<k-2) continue;
    bool adj=true;
    for(int c=0;c<n && adj;c++) if(c!=a && c!=b){
     int l=0; while(l<active && !(common[l]&~v[c].inc[l])) l++;
     if(l==active) adj=false;
    }
    if(!adj) continue;
    Ray x; x.inc=common; x.inc[j/64]|=U(1)<<(j%64);
    I g=0,raw[18];
    for(int i=0;i<k;i++){raw[i]=h[a]*v[b].v[i]-h[b]*v[a].v[i];g=gcd(g,raw[i]);}
    if(!g) return -1;
    for(int i=0;i<k;i++){if(raw[i]/g>100000 || raw[i]/g<0) return -2; x.v[i]=raw[i]/g;}
    add.push_back(move(x));
   }
   vector<Ray> next;
   for(int a=0;a<n;a++) if(h[a]>=0){if(!h[a]) v[a].inc[j/64]|=U(1)<<(j%64); next.push_back(move(v[a]));}
   for(auto &x:add)next.push_back(move(x)); v.swap(next);
  }else for(int a=0;a<n;a++)if(!h[a])v[a].inc[j/64]|=U(1)<<(j%64);
 }
 if(int(v.size())>cap)return -3;
 for(int a=0;a<int(v.size());a++)copy_n(v[a].v.begin(),k,out+a*k);
 return v.size();
}
extern "C" void cover(int n,int m,const int16_t *h,int ns,const int16_t *s,uint8_t *left){
 for(int i=0;i<n;i++)if(left[i])for(int a=0;a<ns;a++){
  int j=0;while(j<m && h[i*m+j]>=s[a*m+j])j++;
  if(j==m){left[i]=0;break;}
 }
}
extern "C" int boxes(int k,int nr,const int *V,int nb,const int *simp,const int *B,int cap,int *W){
 I T[18][18]={}, det=1; int col[18]; I target[18]={};
 for(int i=0;i<k;i++){T[i][i]=1; col[i]=-i-1; for(int a=0;a<nr;a++)target[i]+=V[a*k+i];}
 int n=0;
 for(int b=0;b<nb;b++){
  const int *s=simp+b*k;
  bool keep[18]={}; vector<int> add;
  for(int i=0;i<k;i++){int j=0;while(j<k && col[j]!=s[i])j++;if(j<k)keep[j]=true;else add.push_back(s[i]);}
  for(int a:add){
   I z[18]={};
   for(int i=0;i<k;i++)for(int j=0;j<k;j++)z[i]+=T[i][j]*V[a*k+j];
   int p=0;while(p<k && (keep[p]||!z[p]))p++;
   if(p==k || llabs(z[p])>=10000000) return -1;
   for(int i=0;i<k;i++)if(i!=p)for(int j=0;j<k;j++){
    I u=z[p]*T[i][j]-z[i]*T[p][j]; I x=u/det;
    if(x*det!=u || llabs(x)>10000000)return -2;
    T[i][j]=x;
   }
   det=z[p]; keep[p]=true; col[p]=a;
  }
  int den=llabs(det),sgn=det>0?1:-1; if(den%7 || den>100000)return -3;
  bool op[18]={};
  for(int i=0;i<k;i++){
   I sign=0; for(int j=0;j<k;j++)sign+=T[i][j]*target[j];
   if(!sign){int j=0;while(j<k && !T[i][j])j++;if(j==k)return -4;sign=T[i][j];}
   op[i]=sign*sgn>0;
  }
  vector<A> group(1);
  if(den>7){
   vector<A> gen;
   for(int j=0;j<k;j++){
    A x{};bool nonzero=false;
    for(int i=0;i<k;i++){I z=0;for(int l=0;l<k;l++)z+=T[i][l]*B[l*k+j];
     x[i]=((z*sgn)%den+den)%den;nonzero|=x[i]!=0;}
    if(nonzero && find(gen.begin(),gen.end(),x)==gen.end())gen.push_back(x);
   }
   set<A> seen;seen.insert(group[0]);
   for(size_t q=0;q<group.size();q++)for(const A &g:gen){
    A x{};for(int i=0;i<k;i++)x[i]=(group[q][i]+g[i])%den;
    if(seen.insert(x).second)group.push_back(x);
   }
   if(group.size()!=size_t(den/7))return -5;
  }
  for(A &x:group){
   if(n==cap)return -6;
   for(int j=0;j<k;j++){
    I z=0;for(int i=0;i<k;i++)z+=I(!x[i]&&op[i]?den:x[i])*V[col[i]*k+j];
    if(z%den || z/den>=1000)return -7;
    W[n*k+j]=z/den;
   }
   n++;
  }
 }
 return n;
}
'''
tmp=tempfile.TemporaryDirectory(); root=Path(tmp.name)
(root/"r.cc").write_text(cpp)
subprocess.run(["c++","-O3","-march=native","-std=c++17","-shared","-fPIC",str(root/"r.cc"),"-o",str(root/"r.so")],check=True)
lib=ct.CDLL(str(root/"r.so")); ptr=ct.c_void_p; ci=ct.c_int
lib.rays.argtypes=[ci,ci,ptr,ci,ptr]; lib.rays.restype=ci
lib.boxes.argtypes=[ci,ci,ptr,ci,ptr,ptr,ci,ptr]; lib.boxes.restype=ci
lib.cover.argtypes=[ci,ci,ptr,ci,ptr,ptr]; lib.cover.restype=None
def masks(A):
    return [int.from_bytes(row,"little") for row in np.packbits(A,axis=1,bitorder="little")]
def maximal(sets):
    out=[]
    for z in sorted(set(sets),key=int.bit_count,reverse=True):
        if z and not any(y&z==z for y in out): out.append(z)
    return out
def indices(b):
    while b:
        m=b&-b; yield m.bit_length()-1; b-=m
def triang(V,Z):
    cache={}
    def pull(R,d,prefix,parents):
        if R.bit_count()==d:
            yield prefix+tuple(indices(R)); return
        if R not in cache: cache[R]=maximal(z&R for z in parents if z&R!=R)
        fac=cache[R]; a=R&-R; kids=[f for f in fac if not a&f]; assert kids
        for f in kids:
            assert f.bit_count()>=d-1
            yield from pull(f,d-1,prefix+(a.bit_length()-1,),fac)
    return pull((1<<len(V))-1,V.shape[1],(),Z)
def check(t):
    ids=np.flatnonzero(bits(t)); k=len(ids); J=ids%6+1
    F=setup(ids)
    if F is None: return Counter(infeasible=1)
    buff=np.empty((4096,k),dtype=np.int32); n=lib.rays(k,len(F),F.ctypes.data,len(buff),buff.ctypes.data)
    assert n>=0; V=buff[:n].astype(np.int64)
    if not n or np.any(F@V.sum(axis=0)==0): return Counter(infeasible=1)
    assert np.min(F@V.T)>=0
    V*=np.where((V@J)%7==0,1,7)[:,None]
    V=np.ascontiguousarray(V[np.lexsort((-np.count_nonzero(F@V.T==0,axis=0),V.sum(axis=1)))],dtype=np.int32)
    assert V.max()<1000 and k*1000*int(np.max(abs(F)))<2**24
    zs=masks(F@V.T==0); Z=maximal(zs); F=F[[zs.index(z) for z in Z]]
    B=np.eye(k,dtype=np.int32); B[0]=(-pow(int(J[0]),-1,7)*J)%7; B[0,0]=7
    ss=G[np.all((S&np.array(t))==S,axis=1)][:,ids]@F.T
    assert np.min(ss,initial=0)>=0 and np.max(ss,initial=0)<32767
    seeds=np.ascontiguousarray(ss,dtype=np.int16); Ft=np.asarray(F.T,dtype=np.float32,order="F")
    def remove(h,s,left):
        lib.cover(len(h),len(F),h.ctypes.data,len(s),s.ctypes.data,left.ctypes.data)
    it=triang(V,Z); buff=np.empty((16384,k),dtype=np.int32)
    nt=nr=nb=0; survivors=[]
    while batch:=list(islice(it,1024)):
        batch=np.ascontiguousarray(batch,dtype=np.int32); nt+=len(batch)
        n=lib.boxes(k,len(V),V.ctypes.data,len(batch),batch.ctypes.data,B.ctypes.data,len(buff),buff.ctypes.data)
        assert n>=len(batch),(t,n)
        W=buff[:n]
        assert W.min()>0 and np.all(W@J%7==0)
        h=W.astype(np.float32)@Ft
        assert h.min()>0 and h.max()<32767
        h=np.ascontiguousarray(h,dtype=np.int16); left=np.ones(n,dtype=np.uint8)
        remove(h,seeds,left); nr+=n; nb+=n-int(left.sum())
        if left.any(): survivors.append(W[left!=0].copy())
    ns=0
    if survivors:
        W=np.concatenate(survivors)
        W=W[np.argsort(W.sum(axis=1),kind="stable")]
        h=np.ascontiguousarray(W@F.T,dtype=np.int16)
        left=np.ones(len(W),dtype=np.uint8)
        while left.any():
            i=int(left.argmax()); full=np.zeros(18,dtype=int); full[ids]=W[i]
            x=abc(tuple(full.tolist())); c=lr(*x)
            if c<4: raise RuntimeError(("SMALL",t,W[i].tolist(),x,c))
            ns+=1; remove(h,h[i:i+1],left)
    return Counter(patterns=1,simplices=nt,residues=nr,binary=nb,direct=ns,translated=nr-nb-ns)

assert len(sel)==36
assert check((21,21,27))==Counter(patterns=1,simplices=729,residues=741,binary=724,direct=8,translated=9)
start=time.monotonic(); total={}
for i,(d,k,t) in enumerate(sorted(sel),1):
    res=check(t); key=(d,k); total.setdefault(key,Counter()).update(res)
    print(i,key,t,dict(res),"cumulative",dict(total[key]),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>260: break
print("FINAL",i,t,total,flush=True)
tmp.cleanup()
```
