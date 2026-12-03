```python
from collections import Counter
import sympy as S

q,z = S.symbols("q z")
P = 10000
def ab(e):
    a = (e+P//2)//P
    b = e-a*P
    assert abs(b)<500
    return a,b

def data(mu,k,far,symbolic):
    base = mu[1:]+(0,) if far else (k,)+mu[1:]
    moves = ([i for i in range(1,len(mu)) if base[i]<mu[i]] if far else
             [i for i in range(1,len(mu)) if base[i]>(base+(0,))[i+1]])
    nus = [base]+[tuple(x+(1 if far else -1)*(i==j) for j,x in enumerate(base))
                  for i in moves]
    shifts = [0]+[(base[i] if far else 1-base[i]) for i in moves]
    minshift = min(shifts)
    shifts = [v-minshift for v in shifts]
    cutoff = 3 if far else 4
    def order(xs):
        nonlocal cutoff
        xs = sorted(set(xs))
        if symbolic:
            for x,y in zip(xs,xs[1:]):
                a,b = ab(y-x)
                if a:
                    assert a>0
                    cutoff = max(cutoff,(-b)//a+1)
                else:
                    assert b>0
        return xs
    events = []
    for nu in nus:
        ev = Counter()
        edges = order([1]+[w+1 for w in mu+nu])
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
    edges = order([1,2]+[x for ev in events for x in ev])
    assert edges[0]==1
    common, negative = [], []
    residual = [[] for _ in events]
    counts = [0]*len(events)
    for lo,end in zip(edges,edges[1:]):
        counts = [c+ev[lo] for c,ev in zip(counts,events)]
        if lo==1:
            continue
        m = min(counts)
        if m>0:
            common.append((lo,end-1,m))
        if m<0:
            assert end-lo<20
            negative += list(range(lo,end))*(-m)
        for out,c in zip(residual,counts):
            if c>m:
                assert end-lo<30
                out.extend(x for x in range(lo,end) for _ in range(c-m))
    assert all(c+ev[edges[-1]]==0 for c,ev in zip(counts,events))
    return common,negative,residual,shifts,cutoff,minshift+sum(w*(w-1)//2 for w in base)

def generic(mu,k,far):
    common,den,res,shift,cut,_ = data(mu,k,far,True)
    m = max(map(len,res))
    def binmul(f,d):
        g = f.copy()
        for e,c in f.items():
            g[e+d] -= c
        return Counter({e:c for e,c in g.items() if c})
    f = Counter()
    for i,ds in enumerate(res):
        g = Counter({shift[i]:1 if i else -1})
        for d in ds+[1]*(m-len(ds)):
            g = binmul(g,d)
        f.update(g)
    f = Counter({e:c for e,c in f.items() if c})
    for d in den:
        orig,g = f.copy(),Counter()
        while f:
            e=max(f)
            assert ab(e)[0]>=ab(d)[0]
            c=-f.pop(e)
            g[e-d]+=c
            f[e-d]-=c
            if not f[e-d]:
                del f[e-d]
        assert binmul(g,d)==orig
        f,m=g,m-1
    bmin = min(ab(e)[1] for e in f)
    poly = sum(c*z**ab(e)[0]*q**(ab(e)[1]-bmin) for e,c in f.items())
    print("generic cutoff, q-prefactor, pole order, factored polynomial:",
          cut,bmin,m,S.factor(poly),flush=True)
    return cut

def small(mu,k,far,seed=False):
    common,den,res,shift,_,v = data(mu,k,far,False)
    def br(d):
        return S.Poly.from_list([1]*d,q,domain=S.ZZ)
    one = br(1)
    f = sum(((1 if i else -1)*S.Poly(q**shift[i],q)*S.prod(map(br,ds))
             for i,ds in enumerate(res)),one-one)
    for lo,hi,b in common:
        for d in range(lo,hi+1):
            f *= br(d)**b
    for d in den:
        f=f.exquo(br(d))
    assert all(x>=0 for x in f.all_coeffs())
    if seed:
        # Express the whole seed polynomial in q-brackets by divisibility inversion.
        assert f.nth(0)!=0
        cyc={}
        work=f
        for d in range(2,f.degree()+2):
            c=S.Poly(S.cyclotomic_poly(d,q),q)
            while work.rem(c).is_zero:
                work=work.exquo(c)
                cyc[d]=cyc.get(d,0)+1
        print("seed q-shift, non-cyclotomic remainder:",v,work.as_expr())
        brackets={}
        for d in sorted(cyc,reverse=True):
            b=cyc[d]-sum(b for h,b in brackets.items() if h%d==0)
            if b:
                brackets[d]=b
        print("seed bracket exponents:",sorted(brackets.items()))
    return (v if not f.is_zero else None, f.degree()+v if not f.is_zero else None)

families = [
    (lambda k:(k+2,k,k-1),2),
    (lambda k:(k+2,k,2,1),2),
    (lambda k:(k+2,k,k-1,1),2),
    (lambda k:(k+2,k,k-1,2),3),
    (lambda k:(2*k+1,k,k,2,1),2),
    (lambda N:(N,3,3,2,1),3)]
for idx,(make,start) in enumerate(families):
    far = idx==5
    print("family",idx+1)
    cut = generic(make(P),3 if far else P,far)
    print("finite exceptions (parameter, lower bound on valuation, degree):",
          [(p,*small(make(p),3 if far else p,far,idx==0 and p==4))
           for p in range(start,cut)])
```

