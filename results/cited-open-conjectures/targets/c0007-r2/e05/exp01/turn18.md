```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

# Audit the key dependency of the full-slot exclusion: a regular red pair
# cannot have a 12-side. Root at the pair itself, not at an eligible K4.
# Allow total degree deficit <=5, so this also tests the one-vacancy case.
start=monotonic()
src=r'''
#include <cstdio>
#include <vector>
int N[12];
std::vector<int> I[13];
void dfs(int n,int seen,int dead,int er){
    if(n==12){
        for(int i=0;i<12;i++)std::printf("%d%c",N[i],i==11?'\n':' ');
        return;
    }
    int over=0;
    for(int i=0;i<n;i++)if(__builtin_popcount((unsigned)N[i])==5)over|=1<<i;
    for(int r:I[n]){
        int hits=((1<<n)-1)^r,ne=er+__builtin_popcount((unsigned)r);
        if((r&over)||(n>=5&&ne<(n-3)*(n-4)/2))continue;
        if(dead & (hits&(hits-1)))continue;
        int s=seen&hits,kill=0;
        if(s)kill=hits&((1<<(31-__builtin_clz((unsigned)s)))-1);
        for(int i=0;i<n;i++)if(r>>i&1)N[i]|=1<<n;
        N[n]=r;
        if(n<11){
            auto &a=I[n+1];a.clear();
            for(int x:I[n]){
                a.push_back(x);
                if(!(r&x)&&__builtin_popcount((unsigned)x)<5)a.push_back(x|(1<<n));
            }
        }
        dfs(n+1,seen|hits,dead|kill,ne);
        for(int i=0;i<n;i++)if(r>>i&1)N[i]^=1<<n;
        N[n]=0;
    }
}
int main(){I[0].push_back(0);dfs(0,0,0,0);}
'''
with TemporaryDirectory() as td:
    a=Path(td)/'catalogue.cc';exe=Path(td)/'catalogue'
    a.write_text(src)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',str(a),'-o',str(exe)],check=True)
    data=subprocess.check_output([str(exe)],timeout=100).splitlines()
A=tuple(range(12)); ae=tuple(combinations(A,2))
reps=[];graphs=[]; hist=Counter()
for ln in data:
    N=tuple(map(int,ln.split()))
    R={e for e in ae if N[e[0]]>>e[1]&1}
    assert not any(all(e in R for e in combinations(q,2)) for q in combinations(A,3))
    assert not any(not R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in combinations(A,6))
    hist[len(R)]+=1
    G=nx.Graph();G.add_nodes_from(A);G.add_edges_from(R)
    if not any(nx.is_isomorphic(G,H) for H in graphs):
        graphs.append(G);reps.append(R)
print('direct 12-side catalogue',dict(hist),'class masks',
      [hex(sum(1<<j for j,e in enumerate(ae) if e in R)) for R in reps],flush=True)

# Branch S = regular pair with side A. Of 11 outsiders, vertices 0..3
# are red only to pivot 0, 4..7 only to pivot 1, 8..10 to neither pivot.
# A tail vertex i has w_i blue edges to A and b_i blue pivot edges. Its
# tail RED degree is 3+b_i+w_i-deficit_i. On A, total deficit equals
# sum(w_i) - (2e(A)-48). These equations sharply limit tail cliques.
T=tuple(range(11));te=tuple(combinations(T,2))
def build(R,attach):
    p=IDPool();P=p.id();C=[[-P]]
    def add(*c):
        if -P not in c:C.append([x for x in c if x!=P])
    def am(xs,k):
        k-=xs.count(-P);xs=[x for x in xs if abs(x)!=P]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def atleast(xs,k):am([-x for x in xs],len(xs)-k)
    def exact(xs,k):am(xs,k);atleast(xs,k)
    cache={}
    def OR(xs):
        xs=tuple(sorted(set(x for x in xs if x!=P)))
        if not xs:return P
        if -P in xs:return -P
        if len(xs)==1:return xs[0]
        if xs not in cache:
            z=p.id();C.append([-z,*xs]);C.extend([[z,-x] for x in xs]);cache[xs]=z
        return cache[xs]
    def AND(xs):return -OR([-x for x in xs])
    def th(xs,k):
        h=[-P]+[P]*k
        for x in xs:h=[-P]+[OR([h[j],AND([x,h[j-1]])]) for j in range(1,k+1)]
        return h
    def thermometer(k):
        h=[p.id() for _ in range(k)]
        for a,b in zip(h,h[1:]):add(-b,a)
        return h
    tau=min(len(s) for j in range(13) for s in combinations(A,j)
            if all(a in s or b in s for a,b in R))
    a=len(R);base=2*a-48
    cap=a+12-36 # f(13) applied to A+{i}
    w=[thermometer(cap) for _ in T]
    d=[thermometer(5) for _ in T]
    red={e:p.id() for e in te}
    rm=lambda i,j:red[tuple(sorted((i,j)))]
    for i in T:
        exact([rm(i,j) for j in T if j!=i]+[-x for x in w[i]]+d[i],3+(1 if i<8 else 2)+cap)
    DA=sum(max(0,4-sum(v in e for e in R)) for v in A)
    atleast(sum(w,[]),base+DA)
    am(sum(w,[])+sum(d,[]),base+5)
    for i in (0,1,2,4,5,6,8,9):
        eq=-P
        for x,y in list(zip(w[i],w[i+1]))+list(zip(d[i],d[i+1])):
            add(-eq,-x,y);eq=AND([eq,OR([-x,y]),OR([x,-y])])
    for sz in (2,3,4,5,6):
        for s in combinations(T,sz):
            edges=[red[e] for e in combinations(s,2)]
            if sz==6:add(*edges);continue
            k=sz+int(max(s)<4 or (min(s)>=4 and max(s)<8))
            guard=[-x for x in edges]
            if k>=5:add(*guard)
            elif k>=3:
                lim=tau if k==3 else 12
                weight=[x for i in s for x in w[i]]
                if len(weight)<lim:add(*guard)
                else:
                    # Only compute thresholds that the sorted weights can reach.
                    # Emit one blocking clause per maximal insufficient vector.
                    from itertools import product
                    for rest in product(range(cap+1),repeat=sz-1):
                        z=lim-1-sum(rest)
                        if not 0<=z<=cap:continue
                        add(*guard,*[w[i][j] for i,j in zip(s,rest+(z,)) if j<cap])
    if attach:
        X={(a,i):p.id() for a in A for i in T} # blue across the cut
        for i in T:exact([X[v,i] for v in A]+[-x for x in w[i]],cap)
        for v in A:
            rd=sum(v in e for e in R)
            atleast([X[v,i] for i in T],rd-4)
        V=tuple(range(25))
        def blue(i,j):
            if j<12:return P if (i,j) in R else -P
            if i<12:return X[i,j-12] if j<23 else P
            if j<23:return -rm(i-12,j-12)
            if i>=23:return P
            return P if ((j==23 and i<16) or (j==24 and 16<=i<20)) else -P
        for k,sign in ((5,1),(6,-1)):
            for q in combinations(V,k):add(*(sign*blue(i,j) for i,j in combinations(q,2)))
        # Every red triangle's common red neighbours form a blue clique;
        # every red pair has a triangle-free common side of size <=12.
        for k,lim in [(2,12),(3,5)]:
            for q in combinations(V,k):
                guard=[blue(i,j) for i,j in combinations(q,2)]
                if -P in guard:continue
                ys=[AND([-blue(*sorted((u,v))) for u in q]) for v in V if v not in q]
                before=len(C);am(ys,lim)
                for clause in C[before:]:clause.extend(x for x in guard if x!=P)
    return C,w,d

def check(label,C,branches,seconds):
    then=monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as ss, Minisat22(bootstrap_with=C) as ck:
        stat=Counter()
        for lim in (2500,12000,50000):
            for k,us in branches.items():
                if not ss.propagate(assumptions=us)[0]:continue
                ss.conf_budget(lim);res=ss.solve_limited(assumptions=us);stat[str(res)]+=1
                if res:return True
                if monotonic()-then>seconds:break
            if monotonic()-then>seconds:break
        remaining=list(branches);digest=sha256();cnt=0
        for line in ss.get_proof() or []:
            if line.startswith('d'):continue
            cl=list(map(int,line.split()));assert cl.pop()==0
            if ck.propagate(assumptions=[-x for x in cl])[0]:continue
            ck.add_clause(cl);cnt+=1;digest.update((' '.join(map(str,cl))+' 0\n').encode())
            if cnt%500==0:
                remaining=[k for k in remaining if ck.propagate(assumptions=branches[k])[0]]
                if not remaining or monotonic()-then>seconds+12:break
        remaining=[k for k in remaining if ck.propagate(assumptions=branches[k])[0]]
        print(label,'unclosed (third group max weight)',remaining,'global RUP',cnt,
              digest.hexdigest(),'solver',dict(stat),flush=True)
        return False if not remaining else None
for j,R in enumerate(reps):
    for attach in (False,True):
        C,w,d=build(R,attach)
        z=w[10]
        branches={k:(([z[k-1]] if k else [])+([-z[k]] if k<len(z) else [])) for k in range(len(z)+1)}
        result=check(('regular 12-side',j,'attachments',attach),C,branches,17 if attach else 6)
        print('side',j,'attachments',attach,'status',result,'elapsed',round(monotonic()-start,1),flush=True)
        if result is False:break
    if monotonic()-start>258:break
```
