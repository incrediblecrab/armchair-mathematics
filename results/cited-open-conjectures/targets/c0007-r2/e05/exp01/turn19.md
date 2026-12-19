```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

# Audit the three remaining 12-side attachment relaxations at 210.
# If xy is red in A, its common-red side contains the two pivots and
# precisely the tails red to both x and y (no third vertex in A).
# All 11- and 12-subsets of THAT side must admit the paper's order.
# Project the 11-catalogue onto four joint edge counts; use exact
# labelled adjacency, not just counts, for the disjoint 12-side.
start=monotonic()
source=r'''
#include <cstdio>
#include <set>
#include <vector>
#include <array>
using namespace std;
int N[12]; vector<int> I[13]; set<array<int,7>> sig;
long long visits[13];
int pc(int x){return __builtin_popcount((unsigned)x);}
int between(int a,int b){int k=0;for(;a;a&=a-1)k+=pc(N[__builtin_ctz((unsigned)a)]&b);return k;}
void dfs(int n,int seen,int dead,int er){
    visits[n]++;
    if(n==11){
        for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(N[i]>>j&1){
            int a=N[i]^(1<<j),b=N[j]^(1<<i),c=2047^(a|b|(1<<i)|(1<<j));
            if(pc(a)>4||pc(b)>4||pc(c)>3)continue;
            sig.insert({pc(a),pc(b),pc(c),between(a,b),between(a,c),between(b,c),between(c,c)/2});
        }
        return;
    }
    int over=0;for(int i=0;i<n;i++)if(pc(N[i])==5)over|=1<<i;
    for(int r:I[n]){
        int hits=((1<<n)-1)^r,ne=er+pc(r),s=seen&hits;
        if((r&over)||(n>=5&&ne<(n-3)*(n-4)/2)||(dead&(hits&(hits-1))))continue;
        int kill=s?(hits&((1<<(31-__builtin_clz((unsigned)s)))-1)):0;
        for(int i=0;i<n;i++)if(r>>i&1)N[i]|=1<<n;
        N[n]=r;
        if(n<10){
            auto &a=I[n+1];a.clear();
            for(int x:I[n]){a.push_back(x);if(!(r&x)&&pc(x)<5)a.push_back(x|(1<<n));}
        }
        dfs(n+1,seen|hits,dead|kill,ne);
        for(int i=0;i<n;i++)if(r>>i&1)N[i]^=1<<n;
        N[n]=0;
    }
}
int main(){I[0].push_back(0);dfs(0,0,0,0);printf("%lld\n",visits[11]);
for(auto s:sig){for(int x:s)printf("%d ",x);puts("");}}
'''
with TemporaryDirectory() as td:
    a=Path(td)/'counts.cc';b=Path(td)/'counts'
    a.write_text(source)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',str(a),'-o',str(b)],check=True)
    data=subprocess.check_output([str(b)],timeout=70).splitlines()
assert int(data[0])==288512
sig=defaultdict(list)
for line in data[1:]:
    z=tuple(map(int,line.split()));sig[z[:3]].append(z[3:])
print('11-side signatures by pivot group sizes',{s:len(z) for s,z in sig.items()},flush=True)

masks=[0x66313e7bc13c700,0x55295ebbc11c780,0x55295ebbc15c780,
       0x126313e7b613c700,0x214d296d7a16a740]
A=tuple(range(12));tail=tuple(range(11));V=tuple(range(25))
ae=tuple(combinations(A,2));te=tuple(combinations(tail,2));pairs=tuple(combinations(V,2))
def edge(i,j):return (i,j) if i<j else (j,i)
cores=[{e for i,e in enumerate(ae) if mask>>i&1} for mask in masks]
tables={}
def tab12(key):
    if key in tables:return tables[key]
    aa,bb,dd=key
    gs=[0]*aa+[1]*bb+[2]*dd
    pos=[e for e in combinations(range(10),2) if gs[e[0]]!=gs[e[1]] or gs[e[0]]==2]
    rows=set()
    for R in cores:
        for i,j in [(i,j) for e in R for i,j in (e,e[::-1])]:
            u=[v for v in A if v not in (i,j) and edge(i,v) in R]
            v=[k for k in A if k not in (i,j) and edge(j,k) in R]
            w=[k for k in A if k not in (i,j) and k not in u and k not in v]
            if (len(u),len(v),len(w))!=key:continue
            for x,y,z in product(permutations(u),permutations(v),permutations(w)):
                q=x+y+z
                rows.add(sum(1<<l for l,(a,b) in enumerate(pos) if edge(q[a],q[b]) in R))
    print('12-side table',key,'exact red adjacency rows',len(rows),flush=True)
    tables[key]=(pos,rows)
    return tables[key]

def build(R):
    p=IDPool();F=p.id();C=[[-F]];cache={}
    def add(*ls):
        if -F not in ls:C.append([x for x in ls if x!=F])
    def OR(xs):
        xs=tuple(sorted(set(x for x in xs if x!=F)))
        if not xs:return F
        if -F in xs:return -F
        if len(xs)==1:return xs[0]
        if xs not in cache:
            z=p.id();C.append([-z,*xs]);C.extend([[z,-x] for x in xs]);cache[xs]=z
        return cache[xs]
    def AND(xs):return -OR([-x for x in xs])
    def th(xs,k):
        h=[-F]+[F]*k
        for x in xs:
            if x!=F:h=[-F]+[OR([h[j],AND([x,h[j-1]])]) for j in range(1,k+1)]
        return h
    def am(xs,k):
        k-=xs.count(-F);xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def exact(xs,k):am(xs,k);am([-x for x in xs],len(xs)-k)
    def allow(xs,rows):
        memo={}
        def rec(j,ls):
            if not ls:return F
            if j==len(xs):return -F
            a=rec(j+1,[u for u in ls if not u>>j&1])
            b=rec(j+1,[u for u in ls if u>>j&1])
            if a==b:return a
            k=(j,a,b)
            if k not in memo:
                z=p.id();add(-z,xs[j],a);add(-z,-xs[j],b);memo[k]=z
            return memo[k]
        return rec(0,rows)
    X={(v,i):p.id() for v in A for i in tail} # Blue A-tail incidence.
    Y={e:p.id() for e in te}                 # Red internal tail edges.
    blue={}
    for i,j in pairs:
        if j<12:x=F if (i,j) in R else -F
        elif i<12:x=X[i,j-12] if j<23 else F
        elif j<23:x=-Y[i-12,j-12]
        elif i>=23:x=F
        else:x=F if ((j==23 and i<16) or (j==24 and 16<=i<20)) else -F
        blue[i,j]=x
    extra=[]
    for v in range(23):
        ds=[p.id() for _ in range(5)]
        for a,b in zip(ds,ds[1:]):add(-b,a)
        exact([blue[edge(v,u)] for u in V if u!=v]+[-x for x in ds],12)
        extra.append(ds)
    exact(sum(extra,[]),5)
    ha=th(sum(extra[:12],[]),6)
    for sz,sgn in [(5,1),(6,-1)]:
        for q in combinations(V,sz):add(*(sgn*blue[e] for e in combinations(q,2)))
    cap=len(R)-24
    wt=[th([X[v,i] for v in A],cap+1) for i in tail]
    for h in wt:add(-h[-1])
    # Tail labels are free within the three pivot-incidence classes.
    for i in (0,1,2,4,5,6,8,9):
        a=wt[i][1:]+extra[12+i]+[X[v,i] for v in A]
        b=wt[i+1][1:]+extra[13+i]+[X[v,i+1] for v in A]
        eq=-F
        for x,y in zip(a,b):
            add(-eq,-x,y);eq=AND([eq,OR([-x,y]),OR([x,-y])])
    for sz,lim in [(2,12),(3,5)]:
        for q in combinations(V,sz):
            guard=[blue[e] for e in combinations(q,2)]
            if -F in guard:continue
            nb=[AND([-blue[edge(u,v)] for u in q]) for v in V if v not in q]
            l=len(C);am(nb,lim)
            for c in C[l:]:c.extend(x for x in guard if x!=F)
    for s in combinations(tail,2):
        i,j=s
        # The blue-edge bound on A plus two tails is 46.
        am(wt[i][1:]+wt[j][1:]+[-Y[s]],len(R)-20)

    seconds=[]
    for size in (9,10):
        for S in combinations(tail,size):
            gr=tuple(tuple(i for i in S if (0 if i<4 else 1 if i<8 else 2)==j) for j in range(3))
            key=tuple(map(len,gr))
            yes=[AND([-X[v,i] for i in S]) for v in A]
            active=OR([AND([yes[a],yes[b]]) for a,b in sorted(R)])
            if size==10:
                pos,rows=tab12(key);q=sum(gr,())
                add(-active,allow([Y[edge(q[a],q[b])] for a,b in pos],rows))
                seconds.append(active)
            else:
                ls=[[Y[edge(i,j)] for i in gr[a] for j in gr[b]] for a,b in [(0,1),(0,2),(1,2)]]
                ls.append([Y[e] for e in combinations(gr[2],2)])
                eqs=[]
                for xs in ls:
                    h=th(xs,len(xs))+[F]
                    eqs.append([AND([h[i],-h[i+1]]) for i in range(len(xs)+1)])
                good=OR([AND([es[k] for es,k in zip(eqs,z)]) for z in sig[key]])
                add(-active,good)
    return C,blue,ha,OR(seconds)

for j in (2,1,4):
    if monotonic()-start>235:break
    C,B,h,z=build(cores[j])
    keys=[(k,d) for d in (0,1) for k in range(6)]
    us={(k,d):[h[k],-h[k+1],z if d else -z] for k,d in keys}
    before=monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as ss, Minisat22(bootstrap_with=C) as ck:
        stat=Counter();witness=set()
        for lim in (1500,6500,22000,80000):
            for key in keys:
                if key in witness or not ss.propagate(assumptions=us[key])[0]:continue
                ss.conf_budget(lim);r=ss.solve_limited(assumptions=us[key]);stat[str(r)]+=1
                if r:
                    M=set(ss.get_model())
                    red={e for e,x in B.items() if x not in M}
                    K=sum(all(e in red for e in combinations(q,2)) for q in combinations(V,5))
                    A6=sum(not red.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in combinations(V,6))
                    mask=sum(1<<l for l,e in enumerate(pairs) if e in red)
                    assert len(red)==210 and K==0
                    print('12-side relaxation witness only',j,key,hex(mask),'label-order K5/AP6',K,A6,flush=True)
                    if A6==0:raise SystemExit
                    witness.add(key)
                if monotonic()-before>47:break
            if monotonic()-before>47:break
        digest=sha256();cnt=0;left=keys[:]
        for line in ss.get_proof() or []:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:continue
            ck.add_clause(c);cnt+=1;digest.update((' '.join(map(str,c))+' 0\n').encode())
            if cnt%500==0:
                left=[key for key in left if ck.propagate(assumptions=us[key])[0]]
                if not left or monotonic()-before>79:break
        left=[key for key in left if ck.propagate(assumptions=us[key])[0]]
        print('210 regular 12-side',j,'checked UNSAT (side deficit, second 12-side)',
              sorted(set(keys)-set(left)),'unclosed',left,'global RUP',cnt,digest.hexdigest(),
              'solver',dict(stat),'elapsed',round(monotonic()-start,1),flush=True)
```
