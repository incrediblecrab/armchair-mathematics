```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import hashlib
import itertools
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.linalg import cho_factor, cho_solve

start = time.monotonic()
# Recreate the saturated parents; runs need not share a filesystem.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using G=array<int,12>;using W=uint64_t;
int pc(int s){return __builtin_popcount(s);}int f(int s){return __builtin_ctz(s);}
bool edge(const G&g,int s){while(s){int i=f(s);s&=s-1;if(s&g[i])return 1;}return 0;}
bool tri(const G&g,int s){while(s){int i=f(s);s&=s-1;if(edge(g,s&g[i]))return 1;}return 0;}
bool four(const G&g,int s,G&q){while(s){int i=f(s);s&=s-1;int t=s&g[i];while(t){
 int j=f(t);t&=t-1;int u=t&g[j];while(u){int k=f(u);u&=u-1;if(u&g[k]){
 q={i,j,k,f(u&g[k])};return 1;}}}}return 0;}
bool sat(const G&g,int n){for(int i=0;i<n;i++)for(int j=0;j<i;j++)
 if(!(g[i]>>j&1)&&!tri(g,g[i]&g[j]))return 0;return 1;}
bool split(const G&g,int n,int i,int a,int b,bool sym){if(i==n)return 1;
 int x=g[i]&a,y=g[i]&b;
 return ((sym?!edge(g,x):!x)&&split(g,n,i+1,a|(1<<i),b,sym))||
 ((!sym||i)&&(sym?!edge(g,y):!tri(g,y))&&split(g,n,i+1,a,b|(1<<i),sym));}
W mix(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct R{G g;array<W,12> c;};
struct DB{int n;vector<R> all;unordered_map<W,vector<int>> map;
 bool iso(const R&a,const R&b,int used,int mapped,G&p){
 int best=-1,opts=0,ct=n+1;
 for(int i=0;i<n;i++)if(!(used>>i&1)){int want=0,t=a.g[i]&used;
 while(t){want|=1<<p[f(t)];t&=t-1;}int mask=0;for(int j=0;j<n;j++)
 if(!(mapped>>j&1)&&a.c[i]==b.c[j]&&(b.g[j]&mapped)==want)mask|=1<<j;
 if(!mask)return 0;if(pc(mask)<ct){best=i;opts=mask;ct=pc(mask);}}
 if(best<0)return 1;while(opts){int j=f(opts);opts&=opts-1;p[best]=j;
 if(iso(a,b,used|(1<<best),mapped|(1<<j),p))return 1;}return 0;}
 void add(const G&g){R r{g,{}};for(int i=0;i<n;i++)r.c[i]=mix(pc(g[i])+1);
 for(int k=0;k<3;k++){auto c=r.c;for(int i=0;i<n;i++){W z=17*c[i];int t=g[i];
 while(t){z+=c[f(t)];t&=t-1;}r.c[i]=mix(z);}}W h=0;for(auto v:r.c)h+=v;
 auto &b=map[h];for(int j:b){G p{};if(iso(r,all[j],0,0,p))return;}
 b.push_back(all.size());all.push_back(r);}};
void rec(G&g,int n,int u,int d,G lock,DB&out){G q{};
 if(!four(g,u,q)){if(sat(g,n))out.add(g);return;}for(int a=0;a<4;a++)for(int b=0;b<a;b++){
 int i=q[a],j=q[b];if(lock[i]>>j&1)continue;if(pc(g[i])>d&&pc(g[j])>d){
 g[i]^=1<<j;g[j]^=1<<i;rec(g,n,u,d,lock,out);g[i]^=1<<j;g[j]^=1<<i;}
 lock[i]|=1<<j;lock[j]|=1<<i;}}
int main(){DB db{4};G g{};for(int i=0;i<4;i++)g[i]=15^(1<<i);db.add(g);
 for(int n=5;n<=12;n++){DB out{n};int v=n-1;for(auto&r:db.all)for(int u=0;u<(1<<v);u++){
 int d=pc(u);if(d>3*n/4)continue;G h=r.g;bool ok=1;
 for(int i=0;i<v&&ok;i++)ok=pc(h[i])+((u>>i)&1)>=d&&((u>>i&1)||tri(h,h[i]&u));
 if(!ok)continue;h[v]=u;for(int i=0;i<v;i++)if(u>>i&1)h[i]|=1<<v;rec(h,n,u,d,G{},out);}
 db=move(out);}assert(db.all.size()==1683);
 for(auto&r:db.all)if(!split(r.g,12,0,0,0,0)&&!split(r.g,12,0,0,0,1)){
 for(int i=0;i<12;i++)cout<<r.g[i]<<(i==11?'\n':' ');}}
'''
with tempfile.TemporaryDirectory(prefix="ew12-dr-") as tmp:
    exe = str(Path(tmp)/"parents")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=cpp,text=True,check=True)
    raw = subprocess.check_output([exe], timeout=75)
parents = [list(map(int,l.split())) for l in raw.splitlines()]
assert len(parents)==1069
print("regenerated",len(parents),"parents; sha256",hashlib.sha256(raw).hexdigest(),
      "seconds",round(time.monotonic()-start,1),flush=True)

n,d=12,24
ii,jj=np.triu_indices(d)
m=len(ii)
wt=np.where(ii==jj,1.,np.sqrt(2.))
ids=np.arange(4096)
U=((ids[:,None]>>np.arange(n))&1).astype(float)
pairs=list(itertools.combinations(range(n),2))
def mask(rows):
    return sum(((rows[i]>>j)&1)<<k for k,(i,j) in enumerate(pairs))
def symvec(D):
    return D[ii,jj]*wt
def mat(v):
    D=np.empty((d,d))
    D[ii,jj]=D[jj,ii]=v/wt
    return D

def dictionary(rows):
    om=[0]*4096
    for s in range(1,4096):
        lo=s&-s
        t=s^lo
        om[s]=max(om[t],1+om[t&rows[lo.bit_length()-1]])
    om=np.array(om,dtype=np.int8)
    assert om[-1]==4
    atoms=[]
    for i,a in enumerate(rows):
        cols=ids[(ids&a)==ids]
        omit=4095^(1<<i)
        for p,q in ((1,3),(2,2)):
            parts=ids[((ids&omit)==ids)&(om<=p)&(om[omit^ids]<=q)]
            for left in parts:
                cols=cols[(om[cols&left]>=p)&(om[cols&(omit^left)]>=q)]
        assert a in cols
        atoms.extend((i<<12)+cols)
    return np.array(atoms), om<=3

def pd(M):
    A=M.tolist()
    old=1
    for i in range(len(A)):
        p=A[i][i]
        if p<=0:return False
        for j in range(i+1,len(A)):
            for k in range(j,len(A)):
                v=p*A[j][k]-A[i][j]*A[i][k]
                assert v%old==0
                A[j][k]=v//old
        old=p
    return True

def forms(atoms):
    i,h=atoms>>12,atoms&4095
    V=np.hstack((np.eye(n)[i],U[h]))
    return sparse.csr_matrix(V[:,ii]*V[:,jj]*wt),i,h,V

def run(atoms,legal,limit=400):
    M,i,h,V=forms(atoms)
    # Douglas-Rachford feasibility search. Its floating residual is never
    # a certificate; only the two integer PD tests and all integer costs are.
    cuts=[]
    zold=None
    for phase in range(2):
        k=23+len(cuts)
        K0=np.zeros(m); K0[-1]=1.
        L=np.zeros((m,k))
        for j in range(k):
            K=np.zeros((d,d))
            if j<n:
                K[j,n+j]=K[n+j,j]=.5
            elif j<23:
                K[j,j]=1.; K[-1,-1]=-1.
            else:
                r,u,sg=cuts[j-23]
                K[:n,n+r]=K[n+r,:n]=-.5*sg*U[u]
                K[-1,-1]=1.
            L[:,j]=symvec(K)
        bpos=np.r_[np.arange(n),np.arange(23,k)].astype(int)
        eye=sparse.eye(m,format="csr")
        zero=sparse.csr_matrix((m,k))
        A0=sparse.hstack([eye,zero])
        A1=sparse.hstack([eye,-sparse.csr_matrix(L)])
        B=sparse.hstack([sparse.csr_matrix((len(bpos),m)),
                         sparse.eye(k,format="csr")[bpos]])
        H=sparse.csr_matrix((np.full(len(i),.75),(np.arange(len(i)),i)),
                            shape=(len(i),k))
        scale=2/V.sum(axis=1)
        C=sparse.diags(scale)@sparse.hstack([-M,H])
        A=sparse.vstack([A0,A1,B,C],format="csr")
        AT=A.T.tocsr()
        cf=cho_factor((AT@A).toarray(),lower=True,check_finite=False)
        offset=np.r_[np.zeros(m),-K0,np.zeros(len(bpos)),.558*scale]
        if zold is None:
            z=np.zeros(m+k)
            z[:m]=symvec(.09*np.eye(d))
            z[m:m+n]=.12
            z[m+n:m+23]=1/12
        else:
            z=np.r_[zold,np.zeros(k-(len(zold)-m))]
        w=A@z+offset
        for it in range(1,limit+1):
            z=cho_solve(cf,AT@(w-offset),check_finite=False)
            y=A@z+offset
            p=2*y-w
            for b in (0,m):
                ev,Q=np.linalg.eigh(mat(p[b:b+m]))
                p[b:b+m]=symvec((Q*np.maximum(ev,0))@Q.T)
            np.maximum(p[2*m:],0,out=p[2*m:])
            w+=1.55*(p-y)

            if it%20: continue
            v=z[m:].copy()
            v[bpos]=np.maximum(v[bpos],0.)
            D=mat(z[:m])
            R=D-mat(K0+L@v)
            bump=max(0.,-np.linalg.eigvalsh(D)[0],-np.linalg.eigvalsh(R)[0])+2e-8
            shifted=D+bump*np.eye(d)
            approx=(M@symvec(shifted)-.75*v[i]).max()
            if approx>=.5625:continue
            den=1<<34
            if max(np.abs(shifted).max(),np.abs(v).max())>1024:continue
            Di=np.rint(den*shifted).astype(np.int64)
            q=np.rint(den*v).astype(np.int64)
            b=q[:n]
            c=q[23:]
            yy=np.r_[q[n:23],den+c.sum()-q[n:23].sum()]
            K2=np.zeros((d,d),dtype=np.int64)
            K2[n+np.arange(n),n+np.arange(n)]=2*yy
            for j in range(n):
                K2[j,n+j]=K2[n+j,j]=b[j]
            for (r,u,sg),a in zip(cuts,c):
                for j in range(n):
                    if u>>j&1:
                        K2[j,n+r]-=sg*a; K2[n+r,j]-=sg*a
            assert np.all(q[bpos]>=0) and sum(map(int,yy))==den+sum(map(int,c))
            vi=V.astype(np.int64)
            costs=4*((vi@Di)*vi).sum(axis=1)-3*b[i]
            upper=Fraction(int(costs.max()),4*den)
            if upper<=Fraction(9,16) and pd(Di) and pd(2*Di-K2):
                packet=(Di[ii,jj].tolist(),q.tolist(),cuts)
                return (upper,phase,it,packet)
        if phase==0:
            # Positive cone normal on the D-K block gives the separation
            # matrix. Only subsets legal in every parent in this batch qualify.
            normal=mat((p-(2*y-(w-1.55*(p-y))))[m:2*m])
            F=np.diag(normal)[n:].mean()
            for j in range(n):
                ls=ids[legal&((ids&(1<<j))==0)]
                uval=U[ls]@normal[:n,n+j]
                for a in np.argsort(-abs(uval))[:2]:
                    if abs(uval[a])>F+1e-8:
                        cuts.append((j,int(ls[a]),1 if uval[a]>=0 else -1))
            if not cuts:break
            zold=z
    return None

data=[dictionary(g) for g in parents]
print("group dictionaries built; column occurrences",sum(len(a) for a,_ in data),
      "seconds",round(time.monotonic()-start,1),flush=True)
# Test certificate transfer on all labelled parents as well. A transfer is
# accepted only by exact integer costs and independent replacement legality.
col_universe=np.unique(np.concatenate([a for a,_ in data]))
loc=np.full(12*4096,-1,dtype=int);loc[col_universe]=np.arange(len(col_universe))
_,all_i,_,all_V=forms(col_universe)
all_V=all_V.astype(np.int64)
flatloc=np.concatenate([loc[a] for a,_ in data])
beg=np.r_[0,np.cumsum([len(a) for a,_ in data])[:-1]]
covered=np.zeros(len(data),dtype=bool)
legal_table=np.stack([q for _,q in data])
sha=hashlib.sha256()
stats=Counter()
records=[]
failed=[]
# Nearby enumerator outputs often descend from the same smaller parent.
# Try small unions first; split failed unions until reaching actual families.
def visit(group):
    if time.monotonic()-start>271:return
    group=[j for j in group if not covered[j]]
    if not group:return
    atoms=np.unique(np.concatenate([data[j][0] for j in group]))
    legal=legal_table[group].all(axis=0)
    ans=run(atoms,legal,limit=(180 if len(group)>1 else 600))
    stats["solves"]+=1
    if ans is None:
        if len(group)==1:failed.extend(group)
        else:
            mid=len(group)//2
            visit(group[:mid]);visit(group[mid:])
        return
    upper,phase,it,packet=ans
    dv,q,cuts=packet
    Di=np.empty((d,d),dtype=np.int64)
    Di[ii,jj]=Di[jj,ii]=dv
    den=1<<34
    cost=4*((all_V@Di)*all_V).sum(axis=1)-3*np.array(q[:n])[all_i]
    maxima=np.maximum.reduceat(cost[flatloc],beg)
    ok=maxima<=9*den//4
    for _,u,_ in cuts:ok&=legal_table[:,u]
    assert all(ok[j] for j in group)
    take=ok&~covered
    worst=Fraction(int(maxima[take].max()),4*den)
    delta=int(take.sum())
    covered[take]=True
    sha.update(repr((group,packet,np.flatnonzero(take).tolist())).encode())
    stats["packets"]+=1
    stats["transferred"]+=delta-len(group)
    stats["packets_using_replacements"]+=int(any(q[23:]))
    records.append((worst,group,delta,len(cuts),it))
    if len(records)<=3 or len(records)%20==0:
        print("packet",len(records),"group",group,"also covered",delta-len(group),
              "exact worst",str(worst),"replacement multipliers",len(cuts),
              "covered",int(covered.sum()),"seconds",round(time.monotonic()-start,1),flush=True)

for j in range(0,len(data),8):
    if time.monotonic()-start>270:break
    visit(range(j,min(j+8,len(data))))
print("exact parent families covered",int(covered.sum()),"/",len(parents),
      "stats",dict(stats),"unresolved singletons actually attempted",
      [hex(mask(parents[j])) for j in failed if not covered[j]][:20],
      "unprocessed-or-unresolved",np.flatnonzero(~covered)[:30].tolist(),
      "worst exact bound",str(max((r[0] for r in records),default=None)),
      "certificate-stream SHA256",sha.hexdigest(),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
