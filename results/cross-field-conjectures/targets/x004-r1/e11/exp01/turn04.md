```python
from collections import Counter
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog

# Diagnose the 15 fixed-slot flips: does the changed turn merely allow a
# gain, or can the return actually maximize the mover's full adjacent menu?
rows = """
3209685a714 0213465879a 2306985a714 0213465897a 2036985a714
52049317a86 0214356789a 25043917a86 0214356789a 20453197a86
7106954382a 0123546789a 1706549382a 0123546789a 1075643982a
1a065849327 0123564789a 1a056849327 0125364879a 10a56849327
6283510a497 2031456789a 2683150a497 2031456789a 26381054a97
03259476a18 0213456789a 03259476a18 0231456798a 03254976a18
06931584a27 0132456789a 06931584a27 0132456879a 06319584a27
31a25406987 1203456789a 1325a406987 1230456789a 132540a6987
""".strip().splitlines()

def cut(z,i,k):
    r = z[i]
    s = r[:k]+(r[k+1],r[k])+r[k+2:]
    return (z[0],s) if i else (s,z[1])

def lift(z,a,b):
    return tuple(r[:k]+(11,)+r[k:] for r,k in zip(z,(a,b)))

def rr(z):
    rem = set(z[0])
    trace = []
    for t in range(len(rem)):
        g = next(g for g in z[t%2] if g in rem)
        rem.remove(g)
        trace.append(g)
    return tuple(trace)

def prefix(row,trace,i):
    own = set(trace[i::2])
    s = 0
    v = []
    for g in row[:-1]:
        s += g in own
        v.append(s)
    return tuple(v)

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def integers(v):
    f = [Fraction(float(t)).limit_denominator(10**6) for t in v]
    L = lcm(*(x.denominator for x in f))
    return tuple(int(x*L) for x in f)

def local_br(menu,j):
    # A*d >= b: gaps >=1, selected gain >=1, weakly beat every menu entry.
    target = menu[j]
    h = len(target)
    A = [tuple(int(k==l) for l in range(h)) for k in range(h)]
    b = [1]*h
    A.append(sub(target,menu[0]))
    b.append(1)
    for v in menu:
        if v != target:
            A.append(sub(target,v))
            b.append(0)
    if all(dot(r,(1,)*h)>=w for r,w in zip(A,b)):
        return True,(1,)*h
    p = linprog([1]*h,A_ub=[[-t for t in r] for r in A],
                b_ub=[-t for t in b],bounds=(None,None),method="highs")
    if p.success:
        d = integers(p.x)
        assert all(dot(r,d)>=w for r,w in zip(A,b))
        return True,d
    # Infeasibility is counted only with an exact integer Farkas witness.
    dual = linprog([1]*len(A),A_eq=list(zip(*A))+[b],
                   b_eq=[0]*h+[1],bounds=(0,None),method="highs")
    assert dual.success
    y = integers(dual.x)
    assert min(y)>=0 and dot(b,y)>0 and all(dot(c,y)==0 for c in zip(*A))
    return False,tuple((j,w) for j,w in enumerate(y) if w)

def invariant(z):
    m = len(z[0])
    below = [{g:set(r[k+1:]) for k,g in enumerate(r)} for r in z]
    res = []
    for i,r in enumerate(z):
        s = []
        for g in reversed(r):
            c = len(below[0][g] & below[1][g])
            b = sum((m-1-k)%2==i for k in range(1,c+1))
            s.insert(len(s)-b,g)
        res.append(tuple(s))
    return tuple(res)

def exchanged(old,new,i):
    x,y = set(old[i::2]),set(new[i::2])
    return tuple(sorted(x-y)),tuple(sorted(y-x))

tot = Counter()
flip_lifts = set()
examples = {}
for group,line in enumerate(rows):
    q,s1,s2,t1,t2 = [tuple(int(h,16) for h in r) for r in line.split()]
    base,S,T = (tuple(range(11)),q),(s1,s2),(t1,t2)
    old = rr(T)
    for i in range(2):
        before = prefix(base[i],old,i)
        for k in range(10):
            g,h = T[i][k:k+2]
            if S[i].index(g)<S[i].index(h):
                continue
            U = cut(T,i,k)
            old2 = rr(U)
            D = sub(prefix(base[i],old2,i),before)
            if max(D)>0:
                continue
            for a in range(12):
                for b in range(12):
                    pos = (a,b)[i]
                    if pos==k+1:
                        continue
                    root,z,w = (lift(v,a,b) for v in (base,T,U))
                    j = k+int(pos<=k)
                    assert cut(z,i,j)==w
                    t,u = rr(z),rr(w)
                    v0,v1 = (prefix(root[i],tr,i) for tr in (t,u))
                    DD = sub(v1,v0)
                    if max(DD)<=0:
                        continue
                    flip_lifts.add((group,a,b))
                    menu = [v0]+[prefix(root[i],rr(cut(z,i,l)),i) for l in range(11)]
                    ok,cert = local_br(menu,j+1)
                    same_class = invariant(root)==invariant(z)
                    dominated_by = [l for l,v in enumerate(menu)
                                    if min(sub(v,v1))>=0 and v!=v1]
                    tot["flipped edges"] += 1
                    tot["strict gain for every consistent utility"] += min(DD)>=0
                    tot["new item changes owner"] += t.index(11)%2 != u.index(11)%2
                    tot["feasible local BR"] += ok
                    tot["BR with all gaps one"] += sum(v1)==max(map(sum,menu))
                    tot["dominated by one menu entry"] += bool(dominated_by)
                    tot["endpoint matches truth invariant"] += same_class
                    tot["local BR and invariant match"] += ok and same_class
                    key = (ok,same_class)
                    if key not in examples:
                        examples[key] = dict(group=group,slots=(a,b),mover=i+1,
                            cut_1based=j+1,truth=root,endpoint=z,
                            old_trace_pair=(old,old2),new_trace_pair=(t,u),
                            old_lost_gained=exchanged(old,old2,i),
                            new_lost_gained=exchanged(t,u,i),old_D=D,new_D=DD,
                            dominating_menu_indices=dominated_by,certificate=cert,
                            scores_stay_then_cuts=[dot(v,cert) for v in menu] if ok else None,
                            truth_invariant=invariant(root),endpoint_invariant=invariant(z))
assert len(flip_lifts)==15
print("distinct flipped lifts",len(flip_lifts),"edge counts",dict(tot))
for key,example in sorted(examples.items()):
    print("(local BR feasible, invariant equal)",key,example)
```
