```python
from collections import Counter
from dataclasses import dataclass

@dataclass(frozen=True, order=True)
class Aff:
    a: int
    b: int

    def __add__(x, y):
        y = aff(y)
        return Aff(x.a+y.a, x.b+y.b)

    __radd__ = __add__

    def __neg__(x):
        return Aff(-x.a, -x.b)

    def __sub__(x, y):
        return x + (-aff(y))

    def __rsub__(x, y):
        return aff(y) + (-x)

    def __mul__(x, c):
        assert isinstance(c, int)
        return Aff(x.a*c, x.b*c)

    __rmul__ = __mul__

def aff(x):
    return x if isinstance(x, Aff) else Aff(0, x)

P, Z, O = Aff(1,0), aff(0), aff(1)
starts = (2,2,2,3,2,3)

# Proposed full products, not just residuals. An interval (l,h) denotes
# [l]_q...[h]_q. The separate q-shift is handled below.
def specs(f,p):
    if f == 1:
        mu, runs, singles = (p+2,p,p-1), [(1,2*p),(2*p+5,3*p+3)], [p-1,p,p+4]
    elif f == 2:
        mu, runs, singles = (p+2,p,2,1), [(1,p+1),(p+4,2*p+1)], [p-1,p,2*p-1,2*p,3*p,3*p+2,4*p+3]
    elif f == 3:
        mu, runs, singles = (p+2,p,p-1,1), [(1,2*p),(2*p+5,3*p+2)], [p-1,p,p+4,3*p,4*p+3]
    elif f == 4:
        mu, runs, singles = (p+2,p,p-1,2), [(1,2*p),(2*p+5,3*p+1)], [p-1,p,p+4,3*p-1,3*p,4*p+2,4*p+3]
    elif f == 5:
        mu, runs, singles = (2*p+1,p,p,2,1), [(1,2*p),(p,2*p),(3*p+3,4*p)], [p-1,3*p-1,3*p,4*p,5*p+1,6*p+2]
    else:
        mu, runs, singles = (p,3,3,2,1), [(1,p-1)], [2,3,4,5,6,8,9,12,p+5,p+9,p+13]
    runs += [(s,s) for s in singles]
    return tuple(map(aff,mu)), [(aff(l),aff(h)) for l,h in runs]

def certify(f,p):
    mu, formula = specs(f,p)
    far = f==6
    k = aff(3) if far else p
    cut = starts[f-1]
    def order(xs):
        nonlocal cut
        xs = sorted(set(xs))
        for x,y in zip(xs,xs[1:]):
            d = y-x
            if d.a:
                assert d.a>0
                cut = max(cut, (-d.b)//d.a+1)
            else:
                assert d.b>0
        return xs

    base = mu[1:]+(Z,) if far else (k,)+mu[1:]
    order([Z,*mu,*base])
    moves = ([i for i in range(1,len(mu)) if base[i]<mu[i]] if far else
             [i for i in range(1,len(mu)) if base[i]>(base+(Z,))[i+1]])
    nus = [base]+[tuple(x+(1 if far else -1)*(i==j) for j,x in enumerate(base)) for i in moves]
    # All exponents here are relative to sum_i binom(base_i,2).
    shifts = [Z]+[(base[i] if far else 1-base[i]) for i in moves]+[O if far else 1-k]
    signs = [-1]+[1]*len(moves)+[-1]
    events = []
    for nu in nus:
        ev = Counter()
        edges = order([O]+[w+1 for w in mu+nu])
        for lo,end in zip(edges,edges[1:]):
            hm,hv = (sum(w>=lo for w in shape) for shape in (mu,nu))
            assert 0<=hm-hv<=1
            for shape,h,sgn in ((mu,hm,1),(nu,hv,-1)):
                for i in range(h):
                    x = shape[i]+k*(h-i)+(1-k if mu[i]!=nu[i] and hm==hv else 0)
                    ev[x-end+1] += sgn
                    ev[x-lo+1] -= sgn
            for i in range(hv):
                x = k*(i+1)+1
                ev[x-end+1] += 1
                ev[x-lo+1] -= 1
        events.append(ev)
    ev = Counter()
    for lo,hi in formula:
        assert lo>=O and hi+1>=lo
        ev[lo] += 1
        ev[hi+1] -= 1
    events.append(ev)

    # Divide every term of (signed branch sum - proposed product) by its
    # common rational bracket product. Prove the remaining sum identically
    # zero in two independent Laurent indeterminates q and z=q^p.
    edges = order([O,O+1]+[x for ev in events for x in ev])
    assert edges[0]==O
    residual = [[] for _ in events]
    counts = [0]*len(events)
    for lo,end in zip(edges,edges[1:]):
        counts = [c+ev[lo] for c,ev in zip(counts,events)]
        if lo==O:
            continue
        for g,c in zip(residual,counts):
            multiplicity = c-min(counts)
            if multiplicity:
                width=end-lo
                assert width.a==0 and 0<width.b<50
                g.extend(h for j in range(width.b) for h in [lo+j]*multiplicity)
    assert all(c+ev[edges[-1]]==0 for c,ev in zip(counts,events))
    m = max(map(len,residual))
    total = Counter()
    for sgn,v,ds in zip(signs,shifts,residual):
        g = Counter({v:sgn})
        for d in ds+[O]*(m-len(ds)):
            g.subtract({e+d:c for e,c in list(g.items()) if c})
        total.update(g)
    assert not any(total.values()), (f,p,[(e,c) for e,c in total.items() if c][:8])
    return cut, m

for f,start in enumerate(starts,1):
    cut,m = certify(f,P)
    for p in range(start,cut):
        certify(f,aff(p))
    print("family",f,"uniform full bracket product certified for every parameter >=",start,
          "; symbolic range starts at",cut,"; exact exceptions checked:",cut-start,
          "; largest generic residual length:",m)
```
