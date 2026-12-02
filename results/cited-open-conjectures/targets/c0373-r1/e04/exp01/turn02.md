```python
import math, pathlib, pickle, sys, time
import numpy as np

work = pathlib.Path("lis700_a232o4uc").resolve()
sys.path.insert(0, str(work))
import liscore as lc

ps = list(lc.primes())
mods = [np.load(work / f"p{p}.npy", mmap_mode="r") for p in ps]
assert math.prod(ps) > math.factorial(700) and len(ps) % 2 == 0
first = [(p, q, pow(p, -1, q)) for p, q in zip(ps[::2], ps[1::2])]
products = [p*q for p,q,_ in first]
levels = []
while len(products) > 1:
    pairs = [(p,q,pow(p,-1,q)) for p,q in zip(products[::2],products[1::2])]
    levels.append(pairs)
    products = [p*q for p,q,_ in pairs] + (products[-1:] if len(products)%2 else [])

def offset(n):
    return (n-401)*(n+400)//2

def reconstruct(start, stop):
    sl = slice(offset(start), offset(stop))
    xs = []
    for j,(p,q,inv) in enumerate(first):
        a,b = (mods[i][sl].astype(np.uint64) for i in (2*j,2*j+1))
        t = ((b+2*q-a)*inv) % q
        xs.append((a+p*t).astype(object))
    for pairs in levels:
        ys = [a+p*(((b-a)*inv)%q)
              for a,b,(p,q,inv) in zip(xs[::2],xs[1::2],pairs)]
        xs = ys + (xs[-1:] if len(xs)%2 else [])
    flat = xs[0].tolist()
    pos = 0
    for n in range(start,stop):
        a = flat[pos:pos+n]
        pos += n
        assert min(a)>0 and sum(a)==math.factorial(n)
        assert a[0]==a[-1]==1 and a[1]==math.comb(2*n,n)//(n+1)-1
        assert a[-2]==(n-1)**2
        assert a[-3]==(n*(n-3)//2)**2 + math.comb(n-1,2)**2
        yield n,a
    assert pos==len(flat)

# q_k = a_{k-1}a_{k+1}/a_k^2. The exact L update on positive rows is
# q'_k = q_k^2 (1-q_{k-1})(1-q_{k+1})/(1-q_k)^2.
# Enclose it by directed integer division; q=0 at the two endpoints.
def scan(a, bits):
    S = 1 << bits
    lo,hi = [0],[0]
    for u,v,w in zip(a,a[1:],a[2:]):
        d,rem = divmod((u*w)<<bits,v*v)
        lo.append(d)
        hi.append(d+bool(rem))
    lo.append(0)
    hi.append(0)
    trace = []
    for r in range(20):
        i = max(range(len(a)),key=lo.__getitem__)
        if any(hi[j]>=lo[i] for j in range(len(a)) if j!=i):
            return None
        low = 10**12*S//hi[i]
        high = 10**12*S//lo[i]
        if low != high:
            return None
        trace.append((r,i+1,low))
        if 3*hi[i]<=S:
            return ("cert",trace)
        if 3*lo[i]<=S:
            return None
        if lo[i]>S:
            return ("negative-next",trace)
        if hi[i]>=S:
            return None
        nl,nh = [0],[0]
        for j in range(1,len(a)-1):
            l,h = lo[j],hi[j]
            nl.append(l*l*(S-hi[j-1])*(S-hi[j+1])//(S*(S-l)**2))
            num = h*h*(S-lo[j-1])*(S-lo[j+1])
            nh.append(-((-num)//(S*(S-h)**2)))
        lo,hi = nl+[0],nh+[0]
    raise ArithmeticError("no stopping condition through order 19")

def chunks(start, stop):
    return [(n,min(n+8,stop)) for n in range(start,stop,8)]

summary_file = work/"traces.pkl"
summary = pickle.loads(summary_file.read_bytes()) if summary_file.exists() else {}
t0 = time.monotonic()
for start,stop in chunks(670,691)+chunks(401,670)+chunks(691,701):
    if all(n in summary for n in range(start,stop)):
        continue
    for n,a in reconstruct(start,stop):
        (work/f"row{n}.pkl").write_bytes(pickle.dumps(a,protocol=5))
        for bits in (192,384,768):
            result = scan(a,bits)
            if result is not None:
                break
        assert result is not None, ("unresolved",n)
        status,trace = result
        summary[n] = result
        if status!="cert":
            summary_file.write_bytes(pickle.dumps(summary,protocol=5))
            print(n,status,trace,flush=True)
            raise SystemExit
        if 670<=n<=690:
            print(n,"(order, minimizing k, floor(10^12 * min ratio))",
                  trace[-2:],flush=True)
    summary_file.write_bytes(pickle.dumps(summary,protocol=5))
    if time.monotonic()-t0>215:
        break

from itertools import groupby
print("rows",len(summary),"entries",sum(summary),"elapsed",round(time.monotonic()-t0,2))
for r,g in groupby(sorted(summary),key=lambda n:summary[n][1][-1][0]):
    ns=list(g)
    print("order",r,"first",ns[0],"last",ns[-1],"count",len(ns))
if summary:
    def delta(n):
        return summary[n][1][-2][1]-(2-math.sqrt(2))*n
    for n in (min(summary,key=delta),max(summary,key=delta)):
        print("preceding-order k minus predicted k:",n,summary[n][1][-2],delta(n))
```
