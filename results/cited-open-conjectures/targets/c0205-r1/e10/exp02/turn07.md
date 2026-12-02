```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess
import networkx as nx
from pysat.solvers import Minisat22

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v

def tr(a,p):
    return tuple(sum(1<<i for i,r in enumerate(a) if r>>j&1) for j in range(p))

def unions(a):
    t=[0]*(1<<len(a))
    for w in range(1,len(t)):
        t[w]=t[w&(w-1)]|a[(w&-w).bit_length()-1]
    return t

# Separate the spread case from every possible heavy degree of a
# concentrated head. Do not use the charge inequality to omit forests.
trees={}
for n in range(1,13):
    for G in (nx.nonisomorphic_trees(n) if n>1 else [nx.empty_graph(1)]):
        col=nx.single_source_shortest_path_length(G,0)
        for z in (0,1):
            def rooted(v,p):
                return str((col[v]+z)%2)+'('+''.join(sorted(rooted(u,v) for u in G[v] if u!=p))+')'
            key=min(rooted(v,None) for v in G)
            a,b=([v for v in G if col[v]%2==s] for s in (z,1-z))
            trees.setdefault(key,(len(a),len(b),tuple(sum(1<<j for j,v in enumerate(b) if G.has_edge(u,v)) for u in a)))
T=[trees[k] for k in sorted(trees,key=lambda k:(sum(trees[k][:2]),k))]
def forests(i,p,q,c):
    if not c:
        if p==q==0: yield ()
        return
    for j in range(i,len(T)):
        a,b,rows=T[j]
        if (a+b)*c>p+q: break
        if a<=p and b<=q:
            for tail in forests(j,p-a,q-b,c-1):
                yield rows+tuple(r<<b for r in tail)
F=list(forests(0,8,6,3))
assert len(F)==1602

src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,8>; using U=uint64_t;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct R{int w,t,e;};
struct Side{
 int p,all,ng[256]{},low[256]{},id[8][8]{};
 A H{},full{}; U ge[256][5]{},markers=0;
 vector<R> opts; bool seen[2048]{};
 Side(int n,A h,int label[8][8]):p(n),all((1<<n)-1),H(h){
    int i=0;
    for(int m=0;m<=all;m++)if(pc(m)==3){
        U b=U(1)<<i++;markers|=b;
        for(int w=0;w<=all;w++)for(int k=0;k<=pc(m&w);k++)ge[w][k]|=b;
    }
    for(int j=0;j<p;j++){
        full[j]=all^(1<<j);
        for(int k=0;k<8;k++)id[j][k]=label[j][k];
    }
    for(int w=1;w<=all;w++){
        int z=w&(w-1),j=ix(w);
        ng[w]=ng[z]|H[j];low[w]=low[z]+max(0,4-pc(H[j]));
    }
 }
 bool fit(const A& a)const{
    if(low[all]>3*p-3)return false;
    A rev{};U m=markers;
    for(int i=0;i<p;i++)for(int z=a[i];z;z&=z-1)rev[ix(z)]|=1<<i;
    for(int i=0;i<p;i++){if(pc(rev[i])<2)return false;if(pc(rev[i])==2)m&=ge[1<<i][1];}
    int t[256]{},d[256]{},f[256]{},b[256]{};
    for(int w=1;m && w<=all;w++){
        int z=w&(w-1),i=ix(w);
        t[w]=t[z]|a[i];d[w]=d[z]|(t[z]&a[i]);f[w]=f[z]|(d[z]&a[i]);b[w]=b[z]|rev[i];
        if(pc(t[w]&~w)+pc(ng[w])<3)return false;
        int need=3-pc(b[w]&~w);if(need>0)m&=ge[w][need];
        int slack=pc(t[w])+pc(d[w])+pc(f[w])-low[w];
        if(slack<0)return false;if(slack<3)m&=~ge[f[w]][1+slack];
    }
    return m!=0;
 }
 A apply(A a,int w,int t){for(;w;w&=w-1)a[ix(w)]&=~t;return a;}
 void dfs(int start,int mask,const A& a){
    seen[mask]=true;
    for(int i=start;i<(int)opts.size();i++){
        auto r=opts[i];if(!(r.e&~mask))continue;
        A b=apply(a,r.w,r.t);
        if(!start||a==b||fit(b))dfs(i+1,mask|r.e,b);
    }
 }
 vector<int> solve(){
    if(!fit(full))return {};
    map<pair<int,int>,int> rect;
    for(int w=1;w<=all;w++){
        int cap=all^w,g=pc(ng[w]),e=0;
        if(!g||g>3||3-g>pc(cap))continue;
        for(int z=w;z;z&=z-1){
            int i=ix(z);
            for(int t=H[i]&~ng[w^(1<<i)];t;t&=t-1)e|=1<<id[i][ix(t)];
        }
        if(!e)continue;
        for(int b=cap;;b=(b-1)&cap){
            int t=cap^b;if(pc(b)==3-g)rect[{t?w:0,t}]|=e;
            if(!b)break;
        }
    }
    int always=0;
    for(auto kv:rect){
        auto [w,t]=kv.first;
        if(!t)always|=kv.second;
        else if(fit(apply(full,w,t)))opts.push_back({w,t,kv.second});
    }
    dfs(0,always,full);
    vector<int> out;
    for(int m=2047;m>=0;m--)if(seen[m]){
        bool dom=false;for(int u:out)if(!(m&~u)){dom=true;break;}
        if(!dom)out.push_back(m);
    }
    return out;
 }
};
int main(){
 int r;
 while(cin>>r){
    A H{},J{};int id[8][8]{},di[8][8]{},n=0;
    H[0]=r;for(int i=1;i<8;i++)cin>>H[i];
    for(int i=0;i<8;i++)for(int z=H[i];z;z&=z-1){
        int j=ix(z);J[j]|=1<<i;id[i][j]=di[j][i]=n++;
    }
    assert(n==11);auto a=Side(8,H,id).solve(),b=Side(6,J,di).solve();
    cout<<a.size();for(int m:a)cout<<" "<<m;cout<<" "<<b.size();for(int m:b)cout<<" "<<m;cout<<"\n";
 }
}
"""
with TemporaryDirectory() as td:
    exe=str(Path(td)/'upper')
    subprocess.run([shutil.which('c++') or shutil.which('g++'),'-O3','-std=c++17','-x','c++','-','-o',exe],
                   input=src,text=True,check=True)
    lines=subprocess.run([exe],input='\n'.join(' '.join(map(str,H)) for H in F)+'\n',
                         text=True,capture_output=True,check=True).stdout.splitlines()
assert len(lines)==len(F)
def join(P,Q):
    return max((((a|b).bit_count(),a,b) for a in P for b in Q),default=(-1,0,0))
entries=[]
for H,line in zip(F,lines):
    v=list(map(int,line.split())); i=v[0]+1
    P,Q=v[1:i],v[i+1:]; assert v[i]==len(Q)
    entries.append((join(P,Q)[0],H,P,Q))
assert max(e[0] for e in entries)==3

def exact(G,eid,upper,profile):
    # profile -1: Y shore; 0: two indegree-five X vertices;
    # c>0: exactly one indegree-six X vertex with c heavy predecessors.
    p=len(G); allp=(1<<p)-1; ug=unions(G)
    top=0
    def new():
        nonlocal top
        top+=1
        return top
    A=[[new() if i!=j else 0 for j in range(p)] for i in range(p)]
    M=[new() for _ in G]
    C=[]
    def leq(L,k,cond=()):
        if k<0:C.append(list(cond))
        elif k<len(L):C.extend([*cond,*(-v for v in t)] for t in combinations(L,k+1))
    def geq(L,k,cond=()):leq([-v for v in L],len(L)-k,cond)
    leq(M,3);geq(M,3)
    high=[]
    for i,r in enumerate(G):
        g=r.bit_count(); row=[v for v in A[i] if v]
        geq(row,4-g)
        if profile<=0:
            leq(row,(4 if profile<0 else 5)-g)
        else:
            leq(row,6-g)
            if g==profile:
                b=new();high.append(b);geq(row,6-g,(-b,))
        col=[A[j][i] for j in range(p) if j!=i]+[M[i]]
        leq(col,3);geq(col,3)
    if profile>0:C.append(high)
    opt={}
    for w in range(1,allp+1):
        cap=allp^w; g=ug[w].bit_count()
        if not 1<=g<=3 or 3-g>cap.bit_count():continue
        es=sum(1<<eid[i,j] for i in bits(w) for j in bits(G[i]&~ug[w^(1<<i)]))
        if not es or not any(es&~m==0 for m in upper):continue
        for B in combinations(bits(cap),3-g):
            t=cap^sum(1<<j for j in B)
            k=(w,t) if t else (0,0)
            opt[k]=opt.get(k,0)|es
    flags=[[] for _ in range(11)]
    for (w,t),es in opt.items():
        f=new();C.extend([[-f,-A[i][j]] for i in bits(w) for j in bits(t)])
        for k in bits(es):flags[k].append(f)
    score=[new() for _ in flags];C.extend([[-s]+fs for s,fs in zip(score,flags)])
    valid={}
    with Minisat22(bootstrap_with=C) as sl:
        while sl.solve():
            pos={v for v in sl.get_model() if v>0}
            a=tuple(sum(1<<j for j,v in enumerate(row) if v in pos) for row in A)
            m=sum(1<<i for i,v in enumerate(M) if v in pos)
            out,inc=unions(a),unions(tr(a,p));bad=[];actual=0
            for w in range(1,allp+1):
                cap=allp^w;b=out[w]&cap;k=b.bit_count()+ug[w].bit_count()
                if k<3:bad.append([A[i][j] for i in bits(w) for j in bits(cap^b)])
                if k==3:
                    for i in bits(w):
                        for j in bits(G[i]&~ug[w^(1<<i)]):actual|=1<<eid[i,j]
                b=inc[w]&cap
                if b.bit_count()+(m&w).bit_count()<3:
                    bad.append([A[i][j] for i in bits(cap^b) for j in bits(w)]+[M[j] for j in bits(w&~m)])
            if bad:
                for cl in bad:sl.add_clause(cl)
                continue
            assert any(actual&~u==0 for u in upper) and all(actual&~u for u in valid)
            valid[actual]=(a,m)
            sl.add_clause([v for i,v in enumerate(score) if not actual>>i&1])
    return {m:r for m,r in valid.items() if not any(n!=m and m&~n==0 for n in valid)}

def audit(D,prof):
    R=tr(D,14);full=(1<<14)-1
    assert all(not(r>>i&1) and (r.bit_count()==3,R[i].bit_count()==3)==(i<6,i>=6) for i,r in enumerate(D))
    assert sorted(r.bit_count() for r in R[:6])==([4]*4+[5,5] if prof==0 else [4]*5+[6])
    if prof>0:
        i=next(i for i in range(6) if R[i].bit_count()==6)
        assert (R[i]>>6).bit_count()==prof
    SS=[sum(1<<i for i in t) for k in range(3) for t in combinations(range(14),k)]
    def reach(a,u,live):
        seen=todo=1<<u
        while todo:
            b=todo&-todo
            t=a[b.bit_length()-1]&live&~seen
            todo=(todo^b)|t;seen|=t
        return seen
    def passes(a):
        b=tr(a,14);ok=0
        for s in SS:
            live=full^s;u=(live&-live).bit_length()-1
            ok+=all(reach(t,u,live)==live for t in (a,b))
        return ok
    assert passes(D)==106
    W=[];nrem=0
    for u,r in enumerate(D):
        for v in bits(r):
            d=list(D);d[u]^=1<<v
            if passes(d)==106:
                assert u>=6 and v<6
                nrem+=1
            elif u>=6 and v<6:
                for s in SS:
                    if s&((1<<u)|(1<<v)):continue
                    L=reach(d,u,full^s)
                    if not L>>v&1:W.append((u,v,L,s));break
    assert len(W)+nrem==11
    return W,nrem

best={c:-1 for c in range(7)}; three=Counter();digest=sha256();att={}
start=monotonic();nY=nX=0
for up,H,P,Q in sorted(entries,reverse=True):
    if up<0:continue
    J=tr(H,6); deg=[r.bit_count() for r in J]
    wanted=[c for c in range(7) if (c==0 or c in deg) and (up>best[c] or up==3)]
    if not wanted:continue
    edges=[(i,j) for i,r in enumerate(H) for j in bits(r)]
    eid={e:i for i,e in enumerate(edges)}
    a=exact(H,eid,P,-1);nY+=1
    residual=join(a,Q)[0]
    for c in wanted:
        if residual<=best[c] and residual<3:continue
        x=exact(J,{(j,i):k for (i,j),k in eid.items()},Q,c);nX+=1
        sc,p,q=join(a,x);three[c]+=int(sc==3)
        digest.update(repr((H,c,sorted(a),sorted(x),sc)).encode()+b'\n')
        if sc<=best[c]:continue
        Y,my=a[p];XR,mx=x[q]
        D=list(tr(XR,6))+[(r<<6)|g for r,g in zip(Y,H)]
        for i,j in zip(bits(mx),bits(my)):D[i]|=1<<(6+j)
        W,rem=audit(D,c);assert len(W)==sc
        best[c]=sc;att[c]=(D,W,rem)
print('six_by_eight_all_1602_forests_stratified: 0=spread; c>0=concentrated_with_c_heavy_predecessors')
for c in best:
    print('stratum',c,'exact_max',best[c],'orbits_attaining_three',three[c],
          'attainer_(rows,W,removable)',att.get(c))
print('exact_shore_runs',nY,nX,'refinement_manifest',digest.hexdigest(),'sec',round(monotonic()-start,2))
```
