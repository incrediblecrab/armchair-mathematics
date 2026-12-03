```python
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(9)
X, Y = {1, 3, 4, 8}, {2, 5, 7}
P = (1, 5)
E = [(u, v) for u in V for v in V if u != v and
     (u not in X or v not in Y or (u, v) == P)]
M = len(E)
pid = E.index(P) + 1
def mask(it):
    return sum(1 << x for x in it)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
groups = []
for a,b,c in product(permutations((3,4,8)), permutations((0,6)), permutations((2,7))):
    g = list(V)
    for i,j in zip((3,4,8,0,6,2,7), a+b+c):
        g[i] = j
    groups.append((g, [mask(g[i] for i in bits(m)) for m in range(512)]))
orb = Counter(min((p[mask(t)], p[mask(h)]) for _,p in groups)
              for t in combinations(V,3) for h in combinations(sorted(set(V)-Y),3))
raw = []
for K in range(512):
    if K.bit_count() > 2:
        continue
    rem = 511 ^ K
    U = (rem-1) & rem
    while U:
        W = rem ^ U
        C = mask(i for i,(u,v) in enumerate(E) if U>>u&1 and W>>v&1)
        if not (C>>(pid-1)&1):
            raw.append((U,W,2-K.bit_count(),C))
        U = (U-1)&rem
rows = [mask(i for i,(u,w) in enumerate(E) if u==v) for v in V]
cols = [mask(i for i,(w,u) in enumerate(E) if u==v) for v in V]
oh = [M+1+i for i in V]
ih = [M+10+i for i in V]

def formula(T,H):
    cs = sorted({C for U,W,b,C in raw if min((T&U).bit_count(),(H&W).bit_count())<=b},
                key=lambda C:(C.bit_count(),C))
    contain = [0]*M
    for j,C in enumerate(cs):
        for i in bits(C):
            contain[i] |= 1<<j
    cuts = []
    discard = 0
    for j,C in enumerate(cs):
        if not discard>>j&1:
            cuts.append(C)
            sup = (1<<len(cs))-1
            for i in bits(C):
                sup &= contain[i]
            discard |= sup
    top = M+18
    f = [[pid],[oh[1]],[ih[5]]]
    for v in V:
        f.append([oh[v],ih[v]])
        for supp,ports,hi in ((rows[v],T,oh[v]),(cols[v],H,ih[v])):
            ls = [i+1 for i in bits(supp)]
            d = 3-(ports>>v&1)
            f.extend(map(list,combinations(ls,len(ls)-d+1)))
            f.extend([-hi,*q] for q in combinations(ls,len(ls)-d))
            f.extend([hi,*(-x for x in q)] for q in combinations(ls,d+1))
    # Every port-preserving relabeling preserves the problem. Keep the
    # lexicographically least vector of high-degree flags followed by arcs.
    for g,p in groups:
        if p[T]!=T or p[H]!=H or g==list(V):
            continue
        xs = oh+ih+list(range(1,M+1))
        ys = [oh[g[v]] for v in V]+[ih[g[v]] for v in V]+[
                E.index((g[u],g[v]))+1 for u,v in E]
        prefix = []
        for x,y in zip(xs,ys):
            if x==y:
                continue
            f.append(prefix+[-x,y])
            top+=1
            f.append(prefix+[x,y,top])
            f.append(prefix+[-x,-y,top])
            prefix=[-top]
    wit=[[] for _ in E]
    for C in cuts:
        f.append([i+1 for i in bits(C)])
        do=[(r&~C).bit_count()+(T>>v&1) for v,r in enumerate(rows)]
        di=[(r&~C).bit_count()+(H>>v&1) for v,r in enumerate(cols)]
        if min(do+di)<3:
            continue
        for i in bits(C):
            u,v=E[i]
            if any(do[w]+(w==u)==di[w]+(w==v)==3 for w in V):
                continue
            if do[1]+(u==1)<4 or di[5]+(v==5)<4:
                continue
            top+=1
            z=top
            wit[i].append(z)
            f.extend([[-z,i+1],[-z,oh[u]],[-z,ih[v]]])
            f.extend([-z,-(j+1)] for j in bits(C^(1<<i)))
            for w in V:
                if do[w]+(w==u)==3:
                    f.append([-z,-oh[w]])
                if di[w]+(w==v)==3:
                    f.append([-z,-ih[w]])
    bad=[]
    for i,(u,v) in enumerate(E):
        if i+1==pid:
            continue
        top+=1
        bad.append(top)
        f.append([-(i+1),-oh[u],-ih[v],top,*wit[i]])
        f.extend([[-top,i+1],[-top,oh[u]],[-top,ih[v]]])
    return f,bad,top

def bound(base,d):
    f,bad,top=base
    return f+CardEnc.atmost(bad,bound=d,top_id=top,encoding=1).clauses

def full(local,T,H):
    t,h=list(bits(T)),list(bits(H))
    ds=[mask(s) for j in range(3) for s in combinations(range(18),j)]
    F=(1<<18)-1
    def reach(out,u,A):
        q=r=1<<u
        while q:
            b=q&-q
            q^=b
            a=out[b.bit_length()-1]&A&~r
            r|=a
            q|=a
        return r
    for tp,hp in product(permutations(t),permutations(h)):
        arcs=local+[(9+v,9+u) for u,v in local]+[(u,9+v) for u,v in zip(t,tp)]+[
            (9+u,v) for u,v in zip(h,hp)]
        out=[mask(v for a,v in arcs if a==u) for u in range(18)]
        inc=[mask(a for a,v in arcs if v==u) for u in range(18)]
        deg=[(a.bit_count(),b.bit_count()) for a,b in zip(inc,out)]
        assert all(min(d)>=3 and d!=(3,3) for d in deg)
        for s in ds:
            A=F^s
            root=(A&-A).bit_length()-1
            if reach(out,root,A)!=A or reach(inc,root,A)!=A:
                break
        else:
            bad=[]
            for u,v in arcs:
                out[u]^=1<<v
                if all(reach(out,u,F^s)>>v&1 for s in ds if not s&((1<<u)|(1<<v))):
                    bad.append((u,v))
                out[u]^=1<<v
            return out,deg,bad

order=sorted(orb,key=lambda k:(-orb[k],k))
print("port orbits",len(order),"labeled",sum(orb.values()),flush=True)
# First find a verified upper bound, favoring a low defect but not allowing
# a difficult individual instance to exhaust the time for this step.
upper=None
for d in (3,4,5):
    if upper is not None:
        break
    for T,H in order[:100]:
        f=bound(formula(T,H),d)
        with Glucose4(bootstrap_with=f) as s:
            s.conf_budget(1800)
            if s.solve_limited():
                model=set(s.get_model())
                result=full([e for i,e in enumerate(E,1) if i in model],T,H)
                if result:
                    out,deg,bad=result
                    upper=len(bad)
                    print("FULL 172/172",T,H,"masks",out,"degrees (in,out)",deg,
                          "dispensable",bad,"arcs",sum(x.bit_count() for x in out),flush=True)
                    assert upper<=2*d
                    break
        if monotonic()-start>65:
            break

status=Counter()
proofsha=sha256()
checks=0
remaining=[]
for j,(T,H) in enumerate(order):
    if monotonic()-start>254:
        remaining.extend(order[j:])
        break
    f=bound(formula(T,H),2)
    with Glucose4(bootstrap_with=f,with_proof=True) as s:
        s.conf_budget(55000)
        ans=s.solve_limited()
        status[str(ans)]+=1
        if ans is None:
            remaining.append((T,H))
        elif ans:
            model=set(s.get_model())
            print("budget 2 SAT",T,H,"local", [e for i,e in enumerate(E,1) if i in model],
                  "full",full([e for i,e in enumerate(E,1) if i in model],T,H),flush=True)
        else:
            proofsha.update(("%d %d\n"%(T,H)).encode())
            with Minisat22(bootstrap_with=f) as c:
                for ln in list(s.get_proof())+["0"]:
                    if ln.startswith("d"):
                        continue
                    a=list(map(int,ln.split()))
                    assert a.pop()==0
                    ok,_=c.propagate(assumptions=[-x for x in a])
                    assert not ok or c.get_status() is False
                    c.add_clause(a)
                    proofsha.update((" ".join(map(str,a+[0]))+"\n").encode())
                    checks+=1
    if (j+1)%35==0:
        print("budget 2",j+1,dict(status),"elapsed",round(monotonic()-start,1),flush=True)
print("budget 2 result",dict(status),"RUP incl final",checks,proofsha.hexdigest(),
      "unfinished",remaining,"unfinished weight",sum(orb[x] for x in remaining),
      "verified upper",upper,"seconds",round(monotonic()-start,1),flush=True)
```
