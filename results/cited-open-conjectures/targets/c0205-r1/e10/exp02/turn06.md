```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess
import networkx as nx
from pysat.solvers import Minisat22

def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b

def tr(a,n):
    return tuple(sum(1<<i for i,r in enumerate(a) if r>>j&1) for j in range(n))

def unions(a):
    t=[0]*(1<<len(a))
    for w in range(1,len(t)):
        t[w]=t[w&(w-1)]|a[(w&-w).bit_length()-1]
    return t

cat={}
for n in range(1,13):
    for G in (nx.nonisomorphic_trees(n) if n>1 else [nx.empty_graph(1)]):
        col=nx.single_source_shortest_path_length(G,0)
        def key(s):
            def rooted(v,p):
                return str((col[v]+s)%2)+'('+''.join(sorted(rooted(u,v) for u in G[v] if u!=p))+')'
            return min(rooted(v,None) for v in G)
        k=key(0),key(1)
        for s in (0,1):
            a,b=([v for v in G if col[v]%2==z] for z in (s,1-s))
            H=tuple(sum(1<<j for j,v in enumerate(b) if G.has_edge(u,v)) for u in a)
            cat.setdefault(k[s],(k[1-s],len(a),len(b),H))
keys=sorted(cat,key=lambda k:(cat[k][1]+cat[k][2],k))
def forests(x,y,h):
    def rec(pre,i,p,q,c):
        if not c:
            if p or q or (x==y and sorted(pre)>sorted(cat[k][0] for k in pre)): return
            H=[]; offset=0
            for k in pre:
                _,_,b,r=cat[k]
                H.extend(z<<offset for z in r); offset+=b
            yield tuple(H)
            return
        for j in range(i,len(keys)):
            k=keys[j]; _,a,b,r=cat[k]
            if (a+b)*c>p+q: break
            if a<=p and b<=q: yield from rec(pre+(k,),j,p-a,q-b,c-1)
    yield from rec((),0,y,x,14-h)

# Upper bound: jointly impose the zero rectangles for a collection of
# proposed tight witnesses on one shore. Check exact degree-margin
# feasibility by capacitated Hall and all pure boundaries in the maximum
# allowed adjacency. The latter is a relaxation, never an exclusion of a
# connected completion. Retain the antichain of possible witness masks.
src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
#include <cstdint>
using namespace std;
using A=array<int,8>;
using U=uint64_t;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct Rect{int w,t,e;};
struct Side{
 int p,h,all,g[256]{},low[256]{},eid[8][8]{};
 A H{},full{}; U GE[256][5]{},markers=0;
 vector<Rect> opts; vector<bool> seen;
 Side(int p0,int h0,A hh,int id[8][8]):p(p0),h(h0),all((1<<p)-1),H(hh),seen(1<<h,false){
    int idx=0;
    for(int m=0;m<=all;m++)if(pc(m)==3){
        U b=U(1)<<idx++;markers|=b;
        for(int w=0;w<=all;w++)for(int k=0;k<=pc(m&w);k++)GE[w][k]|=b;
    }
    for(int i=0;i<p;i++){
        full[i]=all^(1<<i);
        for(int j=0;j<8;j++)eid[i][j]=id[i][j];
    }
    for(int w=1;w<=all;w++){
        int z=w&(w-1), i=ix(w);
        g[w]=g[z]|H[i]; low[w]=low[z]+max(0,4-pc(H[i]));
    }
 }
 bool fit(const A& a)const{
    if(low[all]>3*p-3)return false;
    A rev{};U m=markers;
    for(int i=0;i<p;i++)for(int z=a[i];z;z&=z-1)rev[ix(z)]|=1<<i;
    for(int i=0;i<p;i++){
        int d=pc(rev[i]); if(d<2)return false;
        if(d==2)m&=GE[1<<i][1];
    }
    int one[256]={},two[256]={},three[256]={},inc[256]={};
    for(int w=1;m && w<=all;w++){
        int z=w&(w-1), i=ix(w);
        one[w]=one[z]|a[i]; two[w]=two[z]|(one[z]&a[i]);
        three[w]=three[z]|(two[z]&a[i]); inc[w]=inc[z]|rev[i];
        if(pc(one[w]&~w)+pc(g[w])<3)return false;
        int need=3-pc(inc[w]&~w);
        if(need>0)m&=GE[w][need];
        int slack=pc(one[w])+pc(two[w])+pc(three[w])-low[w];
        if(slack<0)return false;
        if(slack<3)m&=~GE[three[w]][slack+1];
    }
    return m!=0;
 }
 A apply(A a,int w,int t)const{
    for(;w;w&=w-1)a[ix(w)]&=~t;
    return a;
 }
 void dfs(int start,int mask,const A& a){
    seen[mask]=true;
    for(int i=start;i<(int)opts.size();i++){
        auto r=opts[i];if(!(r.e&~mask))continue;
        A b=apply(a,r.w,r.t);
        if(!start || b==a || fit(b))dfs(i+1,mask|r.e,b);
    }
 }
 vector<int> solve(){
    if(!fit(full))return {};
    map<pair<int,int>,int> rect;
    for(int w=1;w<=all;w++){
        int cap=all^w, d=pc(g[w]), b=3-d;
        if(d<1 || b<0 || b>pc(cap))continue;
        int es=0;
        for(int z=w;z;z&=z-1){
            int i=ix(z);
            for(int t=H[i]&~g[w^(1<<i)];t;t&=t-1)es|=1<<eid[i][ix(t)];
        }
        if(!es)continue;
        for(int B=cap;;B=(B-1)&cap){
            if(pc(B)==b){int T=cap^B;rect[{T?w:0,T}]|=es;}
            if(!B)break;
        }
    }
    int always=0;
    for(auto kv:rect){
        auto [w,t]=kv.first;
        if(!t)always|=kv.second;
        else if(fit(apply(full,w,t)))opts.push_back({w,t,kv.second});
    }
    dfs(0,always,full);
    vector<int> mx;
    for(int m=(1<<h)-1;m>=0;m--)if(seen[m]){
        bool dom=false;for(int n:mx)if((m&~n)==0){dom=true;break;}
        if(!dom)mx.push_back(m);
    }
    return mx;
 }
};
int main(){
 int x,y,h;
 while(cin>>x>>y>>h){
    A H{},J{};int id[8][8]{},di[8][8]{},n=0;
    for(int i=0;i<y;i++){
        cin>>H[i];for(int z=H[i];z;z&=z-1){
            int j=ix(z);J[j]|=1<<i;id[i][j]=di[j][i]=n++;
        }
    }
    assert(n==h);
    auto P=Side(y,h,H,id).solve(), Q=Side(x,h,J,di).solve();
    cout<<P.size();for(int m:P)cout<<" "<<m;
    cout<<" "<<Q.size();for(int m:Q)cout<<" "<<m;
    cout<<"\n";
 }
}
"""

# Exact refinement, needed only if the joined relaxation beats an
# independently audited incumbent. Split the shores before invoking SAT.
def exact_side(G,eid,upper):
    p=len(G); allp=(1<<p)-1; ug=unions(G); h=len(eid)
    top=0
    def new():
        nonlocal top
        top+=1
        return top
    A=[[new() if i!=j else 0 for j in range(p)] for i in range(p)]
    M=[new() for _ in G]
    cnf=[]
    def leq(L,k):
        if k<0: cnf.append([])
        elif k<len(L): cnf.extend([[-j for j in c] for c in combinations(L,k+1)])
    def geq(L,k): leq([-j for j in L],len(L)-k)
    lo=[max(0,4-r.bit_count()) for r in G]
    extra=3*p-3-sum(lo)
    leq(M,3); geq(M,3)
    for i in range(p):
        row=[v for v in A[i] if v]
        geq(row,lo[i]); leq(row,lo[i]+extra)
        col=[A[j][i] for j in range(p) if j!=i]+[M[i]]
        leq(col,3); geq(col,3)
    opt={}
    for w in range(1,allp+1):
        cap=allp^w; g=ug[w].bit_count()
        if not 1<=g<=3 or 3-g>cap.bit_count(): continue
        es=sum(1<<eid[i,j] for i in bits(w) for j in bits(G[i]&~ug[w^(1<<i)]))
        if not es or not any(es&~m==0 for m in upper): continue
        for B in combinations(bits(cap),3-g):
            T=cap^sum(1<<j for j in B)
            key=(w,T) if T else (0,0)
            opt[key]=opt.get(key,0)|es
    flags=[[] for _ in range(h)]
    for (w,T),es in opt.items():
        f=new()
        cnf.extend([[-f,-A[i][j]] for i in bits(w) for j in bits(T)])
        for k in bits(es): flags[k].append(f)
    score=[new() for _ in range(h)]
    cnf.extend([[-s]+fs for s,fs in zip(score,flags)])
    valid={}
    with Minisat22(bootstrap_with=cnf) as sl:
        while sl.solve():
            pos={v for v in sl.get_model() if v>0}
            a=tuple(sum(1<<j for j,v in enumerate(row) if v in pos) for row in A)
            m=sum(1<<i for i,v in enumerate(M) if v in pos)
            out,inc=unions(a),unions(tr(a,p)); bad=[]; actual=0
            for w in range(1,allp+1):
                cap=allp^w; b=out[w]&cap; k=b.bit_count()+ug[w].bit_count()
                if k<3:
                    bad.append([A[i][j] for i in bits(w) for j in bits(cap^b)])
                if k==3:
                    for i in bits(w):
                        for j in bits(G[i]&~ug[w^(1<<i)]): actual|=1<<eid[i,j]
                b=inc[w]&cap
                if b.bit_count()+(m&w).bit_count()<3:
                    bad.append([A[i][j] for i in bits(cap^b) for j in bits(w)]+
                               [M[j] for j in bits(w&~m)])
            if bad:
                for c in bad: sl.add_clause(c)
                continue
            assert any(actual&~z==0 for z in upper)
            assert all(actual&~z for z in valid)
            valid[actual]=(a,m)
            sl.add_clause([v for i,v in enumerate(score) if not actual>>i&1])
    return {m:v for m,v in valid.items() if not any(n!=m and m&~n==0 for n in valid)}

def audit(D,x):
    n=len(D); alln=(1<<n)-1; R=tr(D,n)
    for i,r in enumerate(D):
        assert not (r>>i&1) and (r.bit_count()==3,R[i].bit_count()==3)==(i<x,i>=x)
        assert min(r.bit_count(),R[i].bit_count())==3
    SS=[sum(1<<i for i in t) for j in range(3) for t in combinations(range(n),j)]
    def reach(a,u,live):
        seen=todo=1<<u
        while todo:
            b=todo&-todo
            new=a[b.bit_length()-1]&live&~seen
            todo=(todo^b)|new; seen|=new
        return seen
    def passes(a):
        b=tr(a,n); good=0
        for s in SS:
            live=alln^s; u=(live&-live).bit_length()-1
            good+=reach(a,u,live)==live and reach(b,u,live)==live
        return good
    assert passes(D)==106
    W=[]; rem=[]
    for u,r in enumerate(D):
        for v in bits(r):
            d=list(D); d[u]^=1<<v
            if passes(d)==106:
                assert u>=x and v<x
                rem.append((u,v))
            elif u>=x and v<x:
                for s in SS:
                    if s & ((1<<u)|(1<<v)): continue
                    L=reach(d,u,alln^s)
                    if not L>>v&1: W.append((u,v,L,s)); break
                else: assert False
    return W,rem

cases=[(7,7,10),(7,7,11),(6,8,11)]
seeds=[
    [70,1029,73,4144,8232,70,19,11008,10880,1031,4248,4392,1360,2720],
    [42,25,208,515,100,1092,14,6912,143,2433,12336,13328,11280,864],
    [38,100,50,273,4105,14,14464,519,9729,9473,2136,4264,2248,1808],
]
with TemporaryDirectory() as td:
    exe=str(Path(td)/"shore")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],input=src,text=True,check=True)
    for (x,y,h),D0,nsh in zip(cases,seeds,(646,1016,1602)):
        start=monotonic(); F=list(forests(x,y,h)); assert len(F)==nsh
        data='\n'.join(' '.join(map(str,(x,y,h,*H))) for H in F)+'\n'
        out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=80).stdout.splitlines()
        assert len(out)==len(F)
        catalog=[]; hist=Counter(); digest=sha256()
        for H,line in zip(F,out):
            a=list(map(int,line.split())); i=1+a[0]
            P=a[1:i]; Q=a[i+1:]; assert a[i]==len(Q)
            up=max(((p|q).bit_count() for p in P for q in Q),default=-1)
            hist[up]+=1; catalog.append((up,H,P,Q))
            digest.update(repr((H,P,Q)).encode()+b'\n')
        print('ALL_FORESTS',x,y,h,'relaxed_joint_upper_hist',sorted(hist.items()),
              'Hall_boundary_manifest',digest.hexdigest(),'sec',round(monotonic()-start,2),flush=True)
        W,rem=audit(D0,x); best=len(W); assert best==2 and best+len(rem)==h
        refinements=Counter(); pending=Counter(); ds=sha256()
        for up,H,P,Q in sorted(catalog,reverse=True):
            if up<=best: continue
            if monotonic()-start>79: pending[up]+=1; continue
            E=[(i,j) for i,r in enumerate(H) for j in bits(r)]
            ep={e:i for i,e in enumerate(E)}
            a=exact_side(H,ep,P)
            if max(((p|q).bit_count() for p in a for q in Q),default=-1)<=best:
                refinements['one_side']+=1
                ds.update(repr((H,sorted(a),None)).encode()+b'\n')
                continue
            b=exact_side(tr(H,x),{(j,i):k for (i,j),k in ep.items()},Q)
            refinements['two_sides']+=1
            ds.update(repr((H,sorted(a),sorted(b))).encode()+b'\n')
            sc,p,q=max((((p|q).bit_count(),p,q) for p in a for q in b),default=(-1,0,0))
            if sc>best:
                best=sc; Y,my=a[p]; XR,mx=b[q]
                D=list(tr(XR,x))+[(r<<x)|g for r,g in zip(Y,H)]
                for i,j in zip(bits(mx),bits(my)): D[i]|=1<<(x+j)
                W,rem=audit(D,x); assert len(W)==best and best+len(rem)==h
                print('new_global_best',x,y,h,best,'rows',D,'W',W,'removable',rem,flush=True)
        print('FULL_FOREST_RESULT',x,y,h,'best',best,'refinements',dict(refinements),
              'unresolved_by_upper',sorted(pending.items()),'refinement_manifest',ds.hexdigest(),
              'seconds',round(monotonic()-start,2),flush=True)
```
