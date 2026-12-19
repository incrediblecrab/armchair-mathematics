```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, subprocess, tempfile, time, math, hashlib, json, zlib, base64
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Exhaust a whole stratum, rather than a sample of the surviving IDs.
# Descend from every non-3-colorable saturated completion; prune a
# 3-colorable parent, but NEVER prune a parent merely for having twins,
# being a join, or having passed an interior stationarity test.
tops=list(map(int,"""2184904627632 4346439257856 4385001876236 4385010472608 4385023114113 4387267024468 6558396442272 6571249433008 6575523036033 7126317914032 7677177229088 7683544307360 8211434748817 8761731442096 8761731698432 8761731702272 8770271172256 8774532585120 8778793997984 8778802699936 8778810900416 8778810904320 8778811406400 8778812076800 8778844994560 8778845249536 8778845503488 8783055410848 8787333730048 8787334902528 8791595644992 8795621685312 10956301846840 13185314682944 14282728009504 15341454872320 15354339914496 15388632544000 15390778846976 15392390626048 16440932425216 16490290969152 16492186794056 17029310233472 17041120022304 17041120024224 17041120524384 17441643420320 17454243361537 17591932671648 17591949577984 17591950080064 17591950750464 17591983923200 17591984177152 19735357797120 19750397605296 20843458427456 20878771271572 21942970923904 21947248930816 21964428926976 23036054259120 24163452055552 24163452182528 24167629709824 24167755395840 25260823902984 25260836485512 27442550840992 27442616925344 27442651265696 27993484775180 27996605851296 27996668162816 28531366817536 28531442498304 28546449142496 28546449205984 28546486977968 28548496478720 28548563333632 28548563524096 28548622101248 28548622323456 28548630045184 28548630172160 28548630616576 28548630680064 29626583478016 31829834590080 35119720213248 35119728808448 35119787782912 35119916596096 35123499071489 35124040425472 35124106167296 35124182675456 35124190928896 35132714778624 35132731293696 35132764323840""".split()))
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;using U=uint64_t;using R=array<int,10>;
int lo(int v){return __builtin_ctz(v);}int pc(int v){return __builtin_popcount(v);}
R readg(U c){R a{};for(int j=1,k=0;j<10;j++)for(int i=0;i<j;i++,k++)if(c>>k&1)
 {a[i]|=1<<j;a[j]|=1<<i;}return a;}
void ref(const R&a,R&p,int&k){for(int s=0;s<k;s++)for(int t=0;t<k;t++){
 int cell=p[t];if(!(cell&(cell-1)))continue;int b[11]={},l=0;
 for(int z=cell;z;z&=z-1)b[pc(a[lo(z)]&p[s])]|=z&-z;
 for(int z:b)l+=(z!=0);if(l==1)continue;
 for(int j=k-1;j>t;j--)p[j+l-1]=p[j];int h=t;for(int z:b)if(z)p[h++]=z;
 k+=l-1;ref(a,p,k);return;}}
U canon(const R&a,R p,int k){ref(a,p,k);
 if(k==10){U c=0;for(int j=1,h=0;j<10;j++)for(int i=0;i<j;i++,h++)
 if(a[lo(p[j])]&p[i])c|=U(1)<<h;return c;}
 int t=-1;for(int j=0;j<k;j++)if(pc(p[j])>1&&(t<0||pc(p[j])<pc(p[t])))t=j;
 int seen=0;U best=~U(0);for(int z=p[t];z;z&=z-1){
 int i=lo(z),bit=1<<i;bool twin=false;for(int v=seen;v;v&=v-1){int j=lo(v);
 if(((a[i]^a[j])&~(bit|1<<j))==0){twin=true;break;}}if(twin)continue;seen|=bit;
 R q=p;for(int j=k-1;j>t;j--)q[j+1]=q[j];q[t]=bit;q[t+1]=p[t]^bit;
 best=min(best,canon(a,q,k+1));}return best;}
bool col(const R&a,int left,int x=0,int y=0,int z=0){
 if(!left)return true;int i=-1,best=-1;for(int t=left;t;t&=t-1){int j=lo(t),b=a[j];
 int s=16*((bool)(b&x)+(bool)(b&y)+(bool)(b&z))+pc(b&left);if(s>best){i=j;best=s;}}
 int b=a[i],bit=1<<i,L=left^bit;return (!(b&x)&&col(a,L,x|bit,y,z))||
 (x&&!(b&y)&&col(a,L,x,y|bit,z))||(y&&!(b&z)&&col(a,L,x,y,z|bit));}
bool conn(const R&a,bool comp){int seen=1,todo=1;while(todo){int i=lo(todo);todo&=todo-1;
 int x=(comp?~a[i]:a[i])&1023&~seen;todo|=x;seen|=x;}return seen==1023;}
int main(){U g;unordered_set<U> have,sat;vector<U> todo;
 while(cin>>g){sat.insert(g);if(__builtin_popcountll(g)>=26){have.insert(g);todo.push_back(g);}}
 for(size_t p=0;p<todo.size();p++){U c=todo[p];R a=readg(c);
 if(col(a,1023))continue;bool twin=false;
 for(int i=0;i<10;i++)for(int j=0;j<i;j++)twin|=a[i]==a[j];
 if(!sat.count(c)&&!twin&&conn(a,0)&&conn(a,1))cout<<c<<'\n';
 if(__builtin_popcountll(c)==26)continue;
 for(U z=c;z;z&=z-1){R b=readg(c^(z&-z));R q{};q[0]=1023;
 U id=canon(b,q,1);if(have.insert(id).second)todo.push_back(id);}}
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"g.cpp";p.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",d+"/g"],check=True)
    r=subprocess.run([d+"/g"],input=" ".join(map(str,tops)),text=True,capture_output=True,check=True)
ids=sorted(set(map(int,r.stdout.split())),key=lambda g:(-g.bit_count(),g))
print("exact fixed-core strata",sorted(Counter(g.bit_count() for g in ids).items()),flush=True)
assert {m:sum(g.bit_count()==m for g in ids) for m in (26,27,28,29)}=={26:3115,27:474,28:40,29:1}

# u=w/p, K=Q/p. Every full-support crossing gives
# diag(AKA)=1, 0<=K<=diag(u), sum u<9/4,
# (AK)_ii >= (2/3)u_i, and |(AK)_i 1_T|<=1 for every legal T.
# The nonlinear row norm is sum_j (AK)_ij^2/u_j=1. Use its rational
# supporting planes; all certificate rows use integers.
pairs=list(itertools.combinations_with_replacement(range(10),2))
P=np.array(pairs);ii,jj=P.T
eye=np.eye(65,dtype=np.int64);U=eye[:10];us=U.sum(axis=0)
K=np.zeros((10,10,65),dtype=np.int64)
K[ii,jj]=K[jj,ii]=eye[10:]
D=np.zeros_like(K)
for i in range(10):D[i,i]=U[i]
bits=np.array([[(t>>j)&1 for j in range(10)] for t in range(1024)],dtype=np.int64)
lo=np.r_[np.zeros(10,dtype=int),np.where(ii==jj,0,-3)]
hi=np.full(65,3,dtype=int)
bounds=list(zip(lo,hi))+[(0,8)]
def test(g,control=False):
    A=np.zeros((10,10),dtype=np.int64)
    for j in range(10):
        for i in range(j):A[i,j]=A[j,i]=(g>>(j*(j-1)//2+i))&1
    F=np.einsum("ij,jkl->ikl",A,K)
    nbs=[sum(1<<int(j) for j in np.flatnonzero(a)) for a in A]
    ind=np.zeros(1024,dtype=bool);tf=ind.copy();ind[0]=tf[0]=True
    for m in range(1,1024):
        t=m&(m-1);i=(m^t).bit_length()-1
        ind[m]=ind[t] and not t&nbs[i];tf[m]=tf[t] and ind[t&nbs[i]]
    legal=[np.flatnonzero(tf&(bits[:,i]==0)) for i in range(10)]
    rows=[];rhs=[];tags=[]
    def add(a,b,tag):
        if control:assert int(a@x0)<=int(b)*den,(tag,int(a@x0),int(b)*den)
        rows.append(a);rhs.append(int(b));tags.append(tag)
    if control:
        v=np.array([3]*4+[4]*6,dtype=int)
        # K = (9/4) ww', u=(9/4)w
        den=576;x0=np.r_[36*v,v[ii]*v[jj]]
    add(4*us,9,["threshold"])
    for i in range(10):
        h=A[i]@F[i];add(h,1,["station",i,1]);add(-h,-1,["station",i,-1])
        add(2*U[i]-3*F[i,i],0,["diag",i])
        vec=9*(A[i]@U)-4*(us+U[i])
        add(-vec,0,["degree",i])
    # Exact maximal-independent-set mass plane; no assumption on coloring.
    for t in np.flatnonzero(ind)[1:]:
        if all(not ind[t|1<<j] for j in range(10) if not t&1<<j):
            add(3*(bits[t]@U)-us,0,["ind",int(t)])
    for i in range(10):
        for j in range(i):
            if A[i,j]:
                add(-F[i,j],0,["del",i,j]);add(-F[j,i],0,["del",j,i])
            elif ind[nbs[i]&nbs[j]]:
                add(F[i,j],0,["insert",i,j]);add(F[j,i],0,["insert",j,i])
    for i in range(10):
        add(K[i,i]-U[i],0,["boxK",i])
    base=len(rows)
    def psd(H,z):
        a=-np.einsum("i,ijk,j->k",z,H,z,optimize=True)
        return a
    if control:
        assert all(np.max(abs(bits[T]@(F[i]@x0)))<=den for i,T in enumerate(legal))
        print("equality control:",base,"base rows;",2*sum(map(len,legal)),"signed rows",flush=True)
        return
    for step in range(16):
        H=np.array(rows); b=np.array(rhs,dtype=np.int64)
        sc=np.maximum(1,np.maximum(np.max(abs(H),axis=1),abs(b)))
        r=linprog(np.r_[np.zeros(65),1],
                  A_ub=csr_matrix(np.column_stack([H/sc[:,None],-np.ones(len(b))])),
                  b_ub=b/sc,bounds=bounds,method="highs")
        if not r.success:return None,("solver",r.status)
        if r.fun>1e-8:
            nz=np.flatnonzero(r.ineqlin.marginals < -1e-13)
            for L in (10**12,10**16):
                y=[max(0,round(-float(r.ineqlin.marginals[j])*L/int(sc[j]))) for j in nz]
                # All arithmetic in this verification is arbitrary precision.
                v=[0]*65;num=0
                for j,q in zip(nz,y):
                    if not q:continue
                    num+=q*int(b[j])
                    for k in np.flatnonzero(H[j]):v[k]-=q*int(H[j,k])
                num+=sum(max(t*int(l),t*int(h)) for t,l,h in zip(v,lo,hi))
                if num<0:
                    cert=[g,[[tags[j],q] for j,q in zip(nz,y) if q],num]
                    return cert,step
        x=r.x[:-1];u=x[:10];kk=K@x;f=F@x;old=len(rows)
        subset=bits@f.T
        for i,T in enumerate(legal):
            scores=subset[T,i]
            for sign in (-1,1):
                for k in np.argsort(-sign*scores,kind="stable")[:3]:
                    if sign*scores[k]<=1+1e-8:break
                    t=int(T[k]);add(sign*(bits[t]@F[i]),1,["rewire",i,t,sign])
            z=np.rint(32*np.clip(f[i]/np.maximum(u,1e-8),-10,10)).astype(np.int64)
            a=64*(z@F[i])-(z*z)@U
            if a@x>1024.000001:add(a,1024,["norm",i,z.tolist()])
        for neg,B in enumerate((kk,np.diag(u)-kk)):
            es,vs=np.linalg.eigh(B)
            for v in vs[:,es< -1e-8].T:
                z=np.rint(32*v/max(abs(v))).astype(np.int64)
                h=psd(D-K if neg else K,z)
                if h@x>1e-8:add(h,0,["PSD",neg,z.tolist()])
        if old==len(rows):break
    return None,("open",step,np.maximum(1,np.rint(1000*u/max(sum(u),1e-9))).astype(int).tolist())

part=[0]*4+[1]*3+[2]*3
ctl=sum(int(part[i]!=part[j])<<(j*(j-1)//2+i) for j in range(10) for i in range(j))
test(ctl,True)
end=time.monotonic()+240;stats=Counter();archive=[];openids=[];first=True
for j,g in enumerate(ids):
    cert,step=test(g);m=g.bit_count()
    if cert is not None:
        stats[m,"cert"]+=1; archive.append(cert)
        if first and any(row[0][0]=="rewire" for row in cert[1]):
            s=zlib.compress(json.dumps(cert,separators=(",",":")).encode(),9)
            print("portable fixed-core certificate",g,"bytes",len(s),
                  "zlib-base85",base64.b85encode(s).decode(),flush=True)
            first=False
    else:
        stats[m,"open"]+=1;openids.append((g,step))
    if j in (0,40,514) or (j+1)%500==0:
        print("processed",j+1,dict(stats),"last",g,step,flush=True)
    if time.monotonic()>end:break
s=zlib.compress(json.dumps(archive,separators=(",",":")).encode(),9)
print("exact certificate counts",sorted(stats.items()),"unprocessed",len(ids)-j-1,
      "archive bytes",len(s),"sha256",hashlib.sha256(s).hexdigest(),
      "open IDs and seeds",openids[:16],flush=True)
```
