```python
from math import isqrt

def ceildiv(x, y):
    return -(-x // y)

def normalized(n, k, U):
    # Enclose U*P/T. The positive term ratio is < 2/(h+1) for k > n/2.
    assert 2*k > n
    tl = th = sl = sh = U
    for h in range(n-k):
        a = (n-k-h)*(2*k+2*h)*(2*k+2*h+1)
        b = (k+h+1)**2*(h+1)*(2*k+h)
        tl, th = tl*a//b, ceildiv(th*a, b)
        if th <= 2 and h >= 1:
            return (sl-th, sh) if h%2 == 0 else (sl, sh+th)
        if h%2 == 0:
            sl, sh = sl-th, sh-tl
        else:
            sl, sh = sl+tl, sh+th
    return sl, sh

def run(p):
    n, D = 1 << p, p-2
    U = 1 << (p*(p+1)//2 + 6*p + 100)
    f = 2*n-isqrt(2*n*n)-1
    left, right = f-3, f+4
    pred = (4*n+3-isqrt(2*(2*n-1)**2)-1)//2
    start = left-D
    c = [normalized(n,k,U) for k in range(start-1, right+D+2)]
    assert all(0 < lo <= hi for lo,hi in c)
    row = []
    for k,(a,b,c1) in enumerate(zip(c,c[1:],c[2:]), start):
        t = U*k*k*(n-k)
        v = (k+1)**2*(n-k+1)
        row.append((t*a[0]*c1[0]//(v*b[1]**2),
                    ceildiv(t*a[1]*c1[1],v*b[0]**2)))
    winners, bounds = [], []
    previous_min = U
    for d in range(D+1):
        assert all(0 < lo <= hi < U for lo,hi in row), (p,d)
        sites = row[left-start:right-start+1]
        assert max(hi for lo,hi in sites) < previous_min
        previous_min = min(lo for lo,hi in sites)
        i = max(range(len(sites)),key=lambda i:sites[i][0])
        assert all(sites[j][1] < sites[i][0] for j in range(len(sites)) if j!=i)
        winners.append(i+left-pred)
        if d in (D-1,D):
            low = min(lo for lo,hi in sites)
            high = max(hi for lo,hi in sites)
            assert (8*low > 3*U) if d==D-1 else (8*high < 3*U)
            bounds.append((10**15*low//U,ceildiv(10**15*high,U)))
        if d < D:
            row = [(b[0]**2*(U-a[1])*(U-c[1])//(U*(U-b[0])**2),
                    ceildiv(b[1]**2*(U-a[0])*(U-c[0]),U*(U-b[1])**2))
                   for a,b,c in zip(row,row[1:],row[2:])]
            start += 1
    return pred,winners,bounds

results = {}
for p in range(11,65):
    pred,w,b = run(p)
    results[p] = w,b
    if p in (11,12,13,16,20,24,32,40,48,56,64):
        print("p, initial/final peak k, 10^15 intervals at p-3 and p-2:",
              p,pred+w[0],pred+w[-1],*b,flush=True)
print("winner offsets from floor(corrected center):",
      sorted({i for w,b in results.values() for i in w}))
print("within-window peak moves (p,depth,new offset):",
      [(p,j,w[j]) for p,(w,b) in results.items() for j in range(1,len(w)) if w[j]!=w[j-1]])
print("pooled 10^15 enclosures by transition depth:",
      [(min(b[j][0] for w,b in results.values()),max(b[j][1] for w,b in results.values()))
       for j in (0,1)])
print("certified (p,k,depth) triples:",sum(8*len(w) for w,b in results.values()))
```
