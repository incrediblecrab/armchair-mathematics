```python
from collections import Counter, defaultdict
from math import factorial

N = 34

def top(p):
    return (p[0]+1,) + p[1:] if p else (1,)

def stay(v):
    out = defaultdict(int)
    for p,f in v.items():
        for i in range(1,len(p)):
            if p[i-1] > p[i]:
                out[p[:i]+(p[i]+1,)+p[i+1:]] += f
        out[p+(1,)] += f
    return dict(out)

def norm(v):
    return sum(f*f for f in v.values())

rows = [{0:{():1}}]
h = [{0:1}]
for n in range(1,N+3):
    prev = rows[-1]
    row = {}
    for k in range(1,n+1):
        block = stay(prev.get(k,{}))
        for p,f in prev.get(k-1,{}).items():
            t = top(p)
            block[t] = block.get(t,0)+f
        row[k] = block
    rows.append(row)
    h.append({k:norm(v) for k,v in row.items()})
    assert sum(h[-1].values()) == factorial(n)

stats = defaultdict(Counter)
first = {}
def test(name,value,key,detail):
    stats[name][(value>0)-(value<0)] += 1
    if value<0 and (name not in first or key<first[name][0]):
        first[name]=(key,value,detail)

def mul(a,b):
    out = [0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out

# Instead of grouping by the LATEST first hit (which failed), group by
# the EARLIEST among the four tableaux. At a cutoff r, give each tableau
# with first hit < r a factor z. The z^0 term counts all four hits >= r.
late = {}
full = {}
for k in range(1,N+1):
    for r in range(k,N+2):
        early = rows[r-1].get(k,{})
        H = {}
        for n in range(r-1,N+3):
            block = rows[n].get(k,{})
            ee = norm(early)
            ev = sum(f*block[p] for p,f in early.items())
            H[n] = (h[n].get(k,0)-2*ev+ee,2*(ev-ee),ee)
            assert min(H[n])>=0
            if n<N+2:
                early = stay(early)
        for s in range(max(k,r-1),N+1):
            # For r <= s+1, a tableau first hitting at s+1 or s+2 is
            # never early. Thus the B-isometry subtraction has degree 0.
            q0 = list(H[s+1])
            q1 = list(H[s+2])
            q0[0] -= h[s].get(k-1,0)
            q1[0] -= h[s+1].get(k-1,0)
            assert min(q0+q1)>=0
            lhs,rhs = mul(H[s],q1),mul(H[s+1],q0)
            coeff = tuple(x-y for x,y in zip(lhs,rhs))
            m = (h[s][k]*(h[s+2][k]-h[s+1].get(k-1,0))
                 -h[s+1][k]*(h[s+1][k]-h[s].get(k-1,0)))
            assert sum(coeff)==m
            late[s,k,r] = coeff[0]
            full[s,k] = m
            if k<r<=s:
                test("all four hit at/after cutoff",coeff[0],(s,k,r),coeff)
                test("each exact number of early hits",min(coeff),(s,k,r),coeff)
                test("each upper tail in number of early hits",
                     min(sum(coeff[d:]) for d in range(1,5)),(s,k,r),coeff)
            if r==s+1:
                assert coeff[0]==0

for (s,k),m in sorted(full.items()):
    pieces = tuple(late[s,k,r]-late[s,k,r+1] for r in range(k,s+1))
    assert sum(pieces)==m
    test("each earliest-hit time (per margin)",min(pieces),(s,k),pieces)
    for r,z in enumerate(pieces,k):
        test("individual earliest-hit group",z,(s,k,r),pieces)
    if s-k in (0,1,2) and s<=7:
        print("s,k",s,k,"signed counts by earliest hit k..s",pieces,"M",m)

print("range 1<=k<=s<=",N,"counts (negative,zero,positive)")
for label,c in stats.items():
    print(label,tuple(c[i] for i in (-1,0,1)),"first negative",first.get(label))
```
