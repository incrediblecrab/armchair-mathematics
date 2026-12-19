```python
# Height six: condition on a second nonbinary line, but do not assume any
# other line is zero or binary. Compute certified height caps on every flat
# by propagating exact interval inequalities, including point fractional cuts.
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, subprocess

pt=[1<<i for i in range(8)]
L=[sum(z) for z in combinations(pt,2)]
pairs=[pt[i]|pt[i+4] for i in range(4)]
sub=lambda a,b:a&b==a
X=pairs[0]|pairs[2]
Q=[s|t for s,t in combinations(pairs,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in combinations(pt,3) if not any(sub(sum(z),q) for q in Q)])
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
nm=lambda s:''.join(str(i+1) for i in range(8) if s>>i&1)
Bs=sorted({min(g[l] for g in aut) for l in L})
flat=[0]+pt+L+H+[255]
idx={s:i for i,s in enumerate(flat)}
# Exact dual interval inequality: pack demands with nonnegative integer
# charges q_i, each element of G-U loaded at most d. The resulting row is
# sum q_i h(S_i) <= d h(G) + (sum q_i-d)h(U). All witnesses may be
# chosen nonnegative on the atoms of the interval, by monotonicity of h.
rows=set()
def cut(U,G,ss,qs,d):
    row=Counter()
    for s,q in zip(ss,qs):row[idx[s]]+=q
    row[idx[G]]-=d;row[idx[U]]-=sum(qs)-d
    rows.add(tuple(sorted((i,v) for i,v in row.items() if v)))
for U in flat:
    for G in flat:
        if U==G or not sub(U,G):continue
        cut(U,G,[U],[1],1)
        mid=[s for s in L+H if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(at,mask,fam):
            for j in range(at,len(mid)):
                s=mid[j]
                if (s&~U)&mask:continue
                ff=fam+(s,)
                cut(U,G,ff,[1]*len(ff),1)
                gen(j+1,mask|(s&~U),ff)
        gen(0,0,())
        if U in pt and G==255:
            # Three mutually intersecting plane demands with empty triple
            # intersection off U give the half-integral triangle packing.
            for f in combinations([s for s in mid if s in H],3):
                if (f[0]&f[1]&f[2])!=U:continue
                cut(U,G,f,[1,1,1],2)
jobs=[]
for B in Bs:
    gr=[g for g in aut if g[B]==B]
    skew=[l for l in L if not any(sub(l|B,h) for h in H)]
    for A in sorted({min(g[l] for g in gr) for l in skew}):
        for u,v in product((5,6),(2,3)):jobs.append((B,A,u,v))
# Read the entire cap matrix back, not output of a floating solver.
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
struct Row{vector<pair<int,int>> d;};
using Vec=array<int,79>;
vector<Row> rows;
vector<int> inc[79];
bool prop(Vec& lo,Vec& hi){
    vector<int> q(rows.size());vector<char> in(rows.size(),1);
    for(int r=0;r<(int)q.size();++r)q[r]=r;
    while(!q.empty()){
        int r=q.back();q.pop_back();in[r]=0;
        int slack=0;for(auto [i,c]:rows[r].d)slack-=c*(c>0?lo[i]:hi[i]);
        if(slack<0)return false;
        for(auto [i,c]:rows[r].d){
            bool ch=false;
            if(c>0&&hi[i]>lo[i]+slack/c){hi[i]=lo[i]+slack/c;ch=true;}
            if(c<0&&lo[i]<hi[i]-slack/(-c)){lo[i]=hi[i]-slack/(-c);ch=true;}
            if(ch)for(int s:inc[i])if(!in[s]){in[s]=1;q.push_back(s);}
        }
    }
    return true;
}
int main(){
    int n;if(scanf("%d",&n)!=1)return 2;
    rows.resize(n);
    for(int r=0;r<n;++r){
        int k;if(scanf("%d",&k)!=1)return 2;
        while(k--){int i,c;if(scanf("%d%d",&i,&c)!=2)return 2;
            rows[r].d.push_back({i,c});inc[i].push_back(r);}
    }
    int B,A,u,v;
    while(scanf("%d%d%d%d",&B,&A,&u,&v)==4){
        Vec lo{},hi{};hi.fill(6);for(int i=0;i<9;++i)hi[i]=0;
        for(int i=9;i<37;++i)hi[i]=3;
        lo[78]=hi[78]=12;lo[B]=hi[B]=u;lo[A]=hi[A]=v;
        if(!prop(lo,hi)){puts("CONFLICT");continue;}
        for(int j=9;j<78;++j){
            int t=hi[j];
            while(t>lo[j]){
                auto lb=lo,ub=hi;lb[j]=t;
                if(prop(lb,ub))break;
                --t;
            }
            printf("%d ",t);
        }
        puts("");
    }
}
'''
assert len(flat)==79 and len(jobs)==76
data=[len(rows)]
for r in sorted(rows):data.extend([len(r),*(x for t in r for x in t)])
for B,A,u,v in jobs:data.extend([idx[B],idx[A],u,v])
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"cap.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"cap.cpp"),"-o",str(p/"cap")],check=True)
    res=subprocess.run([str(p/"cap")],input=" ".join(map(str,data)),text=True,
                       capture_output=True,check=True,timeout=140).stdout.splitlines()
assert len(res)==len(jobs)
print("exact packing rows",len(rows),"ordered pair orbits",len(jobs)//4,flush=True)
capstats=defaultdict(Counter)
# A capped, integer separable upper bound for V-lambda P. Per line, price
# the plane incidence by a tunable integer multiple of (c_H-b_L). Valid
# because delta=12-b_L-sum(c_H-b_L)>=0; more generally any price gives a
# valid bound if one maximizes the residual line term over its delta range.
# Use a small LP only to suggest factor prices, then rigorously upper-bound
# the score by MAX over finite line and plane tables using Python integers.
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from math import comb
from time import monotonic
start=monotonic()
def priced(B,A,u,v,caps):
    # Local factor states: line height j, and integral total s=sum(c_H);
    # plane state (height t, adjacent line heights unconstrained except for
    # their already certified minimum). Couple *aggregate* plane heights.
    # This relaxation can only overestimate max(V - lambda*(P+1)).
    lc=caps[:28];hc=caps[28:]
    pen=[[j for j,h in enumerate(H) if sub(l,h)] for l in L]
    pin=[[i for i,l in enumerate(L) if sub(l,h)] for h in H]
    low=[u if l==B else v if l==A else 0 for l in L]
    hl=[max(low[i] for i in f) for f in pin]
    tables=[]
    for i,adj in enumerate(pen):
        T=[]
        for j in range(low[i],lc[i]+1):
            k=len(adj)
            smin=sum(max(j,hl[h]) for h in adj)
            smax=min(sum(hc[h] for h in adj),12+(k-1)*j)
            for s in range(smin,smax+1):
                de=12+(k-1)*j-s
                T.append(((k-1)*j**3-3*de*j*j,
                          (1-de)*comb(j,2)+(k-1)*comb(j,3),[(i,s)]))
        if not T:return "empty",None
        tables.append(T)
    for h,adj in enumerate(pin):
        tables.append([(-t**3,-comb(t,3),[(i,-t) for i in adj]) for t in range(hl[h],hc[h]+1)])
    # Minimize max(V-lambda*(P+1)) over lambda>=0 and 28 pencil prices.
    n=29+len(tables);rr=[];cc=[];dd=[];rhs=[]
    for k,T in enumerate(tables):
        for V,P,ds in T:
            r=len(rhs);rhs.append(-V)
            rr.extend([r,r]);cc.extend([0,29+k]);dd.extend([-P,-1])
            for i,s in ds:rr.append(r);cc.append(1+i);dd.append(s)
    obj=[-166]+[0]*28+[1]*len(tables)
    rr1=linprog(obj,A_ub=coo_matrix((dd,(rr,cc)),shape=(len(rhs),n)).tocsr(),
                b_ub=rhs,bounds=[(0,80)]+[(None,None)]*(n-1),method='highs')
    if not rr1.success:return "unpriced",None
    den=10000;l=max(0,round(rr1.x[0]*den))
    pr=[round(x*den) for x in rr1.x[1:29]]
    upper=1728*den-166*l+sum(max(den*V-l*P+sum(pr[i]*s for i,s in ds)
                                          for V,P,ds in T) for T in tables)
    return upper<den,(upper,den,l)
proofs=defaultdict(list)
examples={}
for (B,A,u,v),line in zip(jobs,res):
    if line=="CONFLICT":
        proofs[u,v].append((nm(B),nm(A),"root conflict"));continue
    caps=list(map(int,line.split()))
    budget=12-u-v
    residual=[c-(u if sub(B,h) else 0)-(v if sub(A,h) else 0) for h,c in zip(H,caps[28:])]
    hist=tuple(sorted(Counter(residual).items()))
    capstats[u,v][max(residual)]+=1
    if max(residual)>budget and (u,v) not in examples:
        examples[u,v]=(nm(B),nm(A),[(nm(h),t) for h,t in zip(H,residual) if t>budget])
    ok,cert=priced(B,A,u,v,caps)
    if ok is True or ok=="empty":proofs[u,v].append((nm(B),nm(A),cert))
    if u==6 and v==3:
        print("6,3",nm(B),nm(A),"residual caps",hist,"exact max(V-lambda(P+1)) upper",cert,flush=True)
print("maximum residual cap across 19 orbits:",dict(capstats),"exceptions to naive budget bound:",examples)
print("whole unrestricted pair-orbit exclusions from these bounds:",dict(proofs),flush=True)
```
