```python
from itertools import combinations as C
from collections import Counter, defaultdict
from time import monotonic
from random import Random
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
rng = Random(42218)
V = range(25)
ALL = (1 << 25) - 1
E = list(C(V, 2))
idx = {e:i for i,e in enumerate(E)}
seed = 0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
E12 = list(C(range(12), 2))
kernels = [0x55295ebb415c780,0x55295ebbc11c780,0x55295ebbc15c780,
           0x5aa8aaafc156780,0x115295ebba15c680]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
def graph12(m):
    g=nx.Graph()
    g.add_nodes_from(range(12))
    g.add_edges_from(e for i,e in enumerate(E12) if m>>i&1)
    return g
reps = defaultdict(list)
for m in kernels:
    g=graph12(m)
    reps[tuple(sorted(d for _,d in g.degree()))].append(g)
kcache={}
def allowed12(a,S):
    u=list(bits(S))
    deg=tuple(sorted((a[v]&S).bit_count() for v in u))
    if deg not in reps:return False
    m=sum(1<<j for j,(x,y) in enumerate(E12) if a[u[x]]>>u[y]&1)
    if m not in kcache:
        g=graph12(m)
        kcache[m]=any(nx.is_isomorphic(g,h) for h in reps[deg])
    return kcache[m]
def cliques(a,S,k):
    if k==1:
        for i in bits(S):yield 1<<i
        return
    while S.bit_count()>=k:
        z=S&-S;S-=z
        for t in cliques(a,S&a[z.bit_length()-1],k-1):yield z|t
def hastri(a,S):
    while S:
        z=S&-S;S-=z;T=S&a[z.bit_length()-1]
        if any(a[j]&T for j in bits(T)):return True
    return False
def adj(m):
    a=[0]*25
    for z in bits(m):
        i,j=E[z];a[i]|=1<<j;a[j]|=1<<i
    return a
def complement(a):
    return [ALL^(1<<i)^x for i,x in enumerate(a)]

# Every avoiding graph stays avoiding in the very same order when any
# blue edge is made red without creating a red K5. Consequently it must
# pass the degree, kernel, and core-density bounds on EVERY such trajectory,
# even if the original maximum-degree pivot ceases to be a maximum.
# Conversely, a successful terminal order is a valid witness on its own.
def obstruction(a):
    ds=[s.bit_count() for s in a]
    if max(ds)>18:return "degree"
    for i,x in enumerate(a):
        if ds[i]>=17:
            twice=sum((a[j]&x).bit_count() for j in bits(x))
            if twice>2*({17:89,18:96}[ds[i]]):return "pivot-core density"
        for j in bits(x&~((1<<(i+1))-1)):
            y=x&a[j];n=y.bit_count()
            if n>12:return "red pair"
            if n==12 and not allowed12(a,y):return "12-kernel"
            for h in bits(y&~((1<<(j+1))-1)):
                if (y&a[h]).bit_count()>5:return "red triangle"
    return None

def saturate(m,t):
    a=adj(m)
    err=obstruction(a)
    if err:return None,err
    blue=list(bits(((1<<300)-1)^m))
    rng.shuffle(blue)
    if t<2:
        blue.sort(key=lambda z:-(max(a[h].bit_count() for h in E[z]) if t==0
                                 else sum(a[h].bit_count() for h in E[z])))
    for z in blue:
        i,j=E[z]
        if hastri(a,a[i]&a[j]):continue
        a[i]|=1<<j;a[j]|=1<<i
        m|=1<<z
        err=obstruction(a)
        if err:return None,err
    assert all(hastri(a,a[i]&a[j]) for i,j in E if not a[i]>>j&1)
    return m,None

def order_test(m,seconds):
    deadline=monotonic()+seconds
    a=adj(m);blue=complement(a)
    def lt(i,j):
        return 1+idx[i,j] if i<j else -1-idx[j,i]
    F=[]
    for i,j,k in C(V,3):
        F.extend(([-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]))
    for i,j in E:
        if not (a[i]^a[j])&~((1<<i)|(1<<j)):F.append([lt(i,j)])
    added=[]
    order=list(V)
    with Solver(name='g4',bootstrap_with=F) as s:
        for _ in range(1200):
            if monotonic()>deadline:return 'incomplete'
            B=[sum(1<<j for j in V if blue[u]>>order[j]&1) for u in order]
            ct=0
            for b in range(1,21):
                for e in bits(B[b]&((1<<24)-(1<<(b+3)))):
                    ls=[(v,f) for f in bits(B[b]&~((1<<(e+1))-1)) for v in bits(B[f]&((1<<b)-1))]
                    for c in bits(B[e]&((1<<(e-1))-(1<<(b+1)))):
                        for h in bits(B[c]&((1<<e)-(1<<(c+1)))):
                            for v,f in ls:
                                q=[order[j] for j in (v,b,c,h,e,f)]
                                cl=[-lt(x,y) for x,y in zip(q,q[1:])]
                                s.add_clause(cl);added.append(cl);ct+=1
            if not ct:
                R={e for e in E if a[order[e[0]]]>>order[e[1]]&1}
                K=sum(all(e in R for e in C(q,2)) for q in C(V,5))
                P=sum(not any(x in R for x in ((v,f),(b,f),(b,e),(c,e),(c,h)))
                      for v,b,c,h,e,f in C(V,6))
                assert K==P==0
                print("25 CERT",hex(sum(1<<z for z,e in enumerate(E) if e in R)),
                      "red edges",len(R),"53130 K5 and 177100 AP6 counts",K,P,flush=True)
                return "SAT"
            s.set_phases(list(range(1,301)))
            s.conf_budget(6000)
            ans=s.solve_limited()
            if ans is False:break
            if ans is None:return "incomplete"
            pos=set(s.get_model())
            order=sorted(V,key=lambda i:sum(lt(h,i) in pos for h in V if h!=i))
        else:return 'incomplete'
    G=F+added
    with Solver(name='g4',bootstrap_with=G,with_proof=True) as ss:
        ss.conf_budget(20000)
        if ss.solve_limited() is not False:return 'unverified'
        proof=ss.get_proof()
    with Solver(name='m22',bootstrap_with=G) as ch:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            assert w[-1]=='0'
            q=list(map(int,w[:-1]))
            assert not ch.propagate(assumptions=[-x for x in q])[0]
            ch.add_clause(q)
        assert not ch.propagate()[0]
    return "RUP"

# Exhaustive max-pivot rows, not a directional-totalizer lower-bound
# assumption. Every counted row has d incident red edges by construction;
# its red-edge count is exactly e(core)+d.
seedA=adj(seed)
status=Counter()
orig_seen={}
terminal_seen={}
found=False
def evaluate(mask):
    global found
    if mask in orig_seen:return orig_seen[mask]
    ends=set()
    for t in range(5):
        end,err=saturate(mask,t)
        if err:
            ans="obstruction: "+err
            orig_seen[mask]=ans
            return ans
        ends.add(end)
    for end in sorted(ends):
        if end not in terminal_seen:
            terminal_seen[end]=order_test(end,1.8 if len(terminal_seen)<12 else .15)
            if len(terminal_seen)<=4:
                print("maximal-red unordered candidate",hex(end),"red edges",end.bit_count(),
                      "ordering",terminal_seen[end],flush=True)
        ans=terminal_seen[end]
        if ans=="SAT":
            found=True;orig_seen[mask]=ans;return ans
        if ans=="RUP":
            orig_seen[mask]="unorderable red completion";return orig_seen[mask]
    orig_seen[mask]="incomplete";return "incomplete"

def rows(p,flips,r):
    corebits=ALL^(1<<p)
    a=seedA[:];a[p]=0
    for j in V:a[j]&=corebits
    cm=seed
    for j in V:
        if j!=p:cm&=~(1<<idx[min(p,j),max(p,j)])
    for z in flips:
        i,j=E[z];a[i]^=1<<j;a[j]^=1<<i;cm^=1<<z
    e0=cm.bit_count()
    if e0+18<210:return
    if max(x.bit_count() for x in a)>18:return
    if next(cliques(a,corebits,5),None) is not None:return
    blue=complement(a)
    if next(cliques(blue,corebits,6),None) is not None:return
    K=list(cliques(a,corebits,4))
    cover=[0]*25
    for t,q in enumerate(K):
        for i in bits(q):cover[i]|=1<<t
    bs5=list(cliques(blue,corebits,5))
    for d in (17,18):
        if e0+d<210 or max(x.bit_count() for x in a)>d:continue
        must=sum(1<<i for i in bits(corebits) if a[i].bit_count()==d)
        if must.bit_count()>24-d:continue
        left=(1<<len(K))-1
        for i in bits(must):left&=~cover[i]
        def dfs(B,U,todo,rem):
            if rem<0 or U.bit_count()<rem:return
            if todo:
                if rem==0:return
                # One unmet K4 is sufficient for complete, disjoint branching.
                q=K[(todo&-todo).bit_length()-1]&U
                while q:
                    z=q&-q;q-=z;U^=z
                    yield from dfs(B|z,U,todo&~cover[z.bit_length()-1],rem-1)
            else:
                for q in C(bits(U),rem):
                    X=B|sum(1<<i for i in q)
                    if not any(w&X==w for w in bs5):yield X
        for X in dfs(must,corebits^must,left,24-d-must.bit_count()):
            mask=cm|sum(1<<idx[min(p,i),max(p,i)] for i in bits(corebits^X))
            assert mask.bit_count()==e0+d>=210
            ans=evaluate(mask)
            status[r,d,ans]+=1
            if found:return

tested=Counter()
for r in (0,1,2):
    todo=list(V)
    if r==2:todo=[4,0,14,2,10,5]+[p for p in V if p not in (4,0,14,2,10,5)]
    for p in todo:
        fixed=[j for j,e in enumerate(E) if p not in e]
        nr=0
        for fs in C(fixed,r):
            if found or monotonic()-start>247:break
            rows(p,fs,r);nr+=1
        tested[r]+=nr
        if r==2 or found:
            print("pivot",p,"radius",r,"core masks tested",nr,
                  "elapsed",round(monotonic()-start,1),flush=True)
        if found or monotonic()-start>247:break
    print("radius",r,"core masks tested",tested[r],"qualifying row outcomes",
          sorted((d,key,v) for (rr,d,key),v in status.items() if rr==r),
          "distinct unordered-input labelled row masks",len(orig_seen),flush=True)
    if found or monotonic()-start>247:break
print("distinct maximal-red ordering problems",len(terminal_seen),
      "ordering outcomes",dict(Counter(terminal_seen.values())),
      "elapsed",round(monotonic()-start,1),flush=True)
```
