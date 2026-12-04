```python
from itertools import product
from math import comb

C = (2, 2, -1, -1, -1, -3)

def indexed_count(q, A, B):
    total = 0
    for Y in range(5*q+1):
        choices = [range((c*Y+b) % q-b, a+1, q) for c,a,b in zip(C,A,B)]
        for d in product(*choices):
            if sum(d) != 5*q-2*Y:
                continue
            lo = [max(0,-v) for v in d]
            hi = [min(b,a-v) for a,b,v in zip(A,B,d)]
            if any(l>h for l,h in zip(lo,hi)) or not sum(lo)<=Y<=sum(hi):
                continue
            # Coefficient of z^Y, with the original indexed-subsequence weights.
            p = [1]
            for a,b,v,l,h in zip(A,B,d,lo,hi):
                out = [0]*(min(Y,len(p)-1+h)+1)
                for y in range(l,h+1):
                    w = comb(a,y+v)*comb(b,y)
                    for k in range(min(len(p),len(out)-y)):
                        out[k+y] += w*p[k]
                p = out
            total += p[Y]
    return total

for q in (8,9):
    A = [q-1]*6
    B = [q-1]*6
    B[4] = 0
    counts = []
    for extra in range(6):
        A[4] = extra
        counts.append(indexed_count(q,A,B))
    print("q",q,"N_5q for 0..5 extra e5 above length 10(q-1):",counts)

# Check the uniform repair of every exceptional floor box. Choose the
# deficient pair j and globally swap sides if needed to set A_j=s>=B_j.
# All other ten caps have combined deficit D <= 2s-5 from q-1.
# Write s=|C_j|t+r, q=8(s+1)+e. In the exceptional boxes s<q/8.
mins = None
cases = 0
for j,c in enumerate(C):
    a = abs(c)
    sign = 1 if c>0 else -1
    v = [sign*x for x in C]
    for r in range(a):
        t0 = max(1,(3-r+a-1)//a)
        for i in range(6):
            if i==j:
                continue
            def margins(t,e):
                s = a*t+r
                q = 8*(s+1)+e
                D = 2*s-5
                Y = (2 if v[i]<0 else 3)*q+sign*t
                # One of the five i must permit the wrap: if all fail,
                # their deficits total at least sum_{i!=j}|C_i|t.
                wrap_slack = (sum(map(abs,C))-a)*t-D-1
                # For a permitted i, d_i=v_i*t +/- q; all other d_k=v_k*t.
                # The four regular pairs alone supply the upper Y bound.
                P = sum(max(0,v[k]) for k in range(6) if k not in (i,j))
                return (wrap_slack, q-1-D-3*t, Y-(q+6*t),
                        4*(q-1)-D-P*t-Y)
            b = margins(t0,0)
            dt = tuple(y-x for x,y in zip(b,margins(t0+1,0)))
            de = tuple(y-x for x,y in zip(b,margins(t0,1)))
            assert min(b+dt+de)>=0
            mins = b if mins is None else tuple(map(min,zip(mins,b)))
            cases += 1
print("affine repair cases:",cases,"minimum base margins:",mins,
      "all margins nondecreasing in t and e")
```
