```python
import mpmath as mp
mp.mp.dps = 105

# A small absolute discriminator on the right can just mean A_j is small.
# On the same soft edge, also measure the fraction of 2*A_j canceled by
# (log A_j)''. A sign reversal requires this fraction to exceed 1.
J, order = 18, 84
s, h = mp.mpf(32), -mp.mpf(1)/8
q, p = mp.airyai(s), mp.airyai(s, 1)
records = [[] for _ in range(J+1)]

def log2jet(c):
    w = []
    for r in range(len(c)-1):
        w.append(((r+1)*c[r+1] - sum(c[i]*w[r-i] for i in range(1,r+1)))/c[0])
    return [(r+1)*w[r+1] for r in range(len(w)-1)]

while s >= -12:
    c, sq = [q,p], []
    for r in range(order-1):
        sq.append(sum(c[i]*c[r-i] for i in range(r+1)))
        cubic = sum(c[i]*sq[r-i] for i in range(r+1))
        c.append((s*c[r] + (c[r-1] if r else 0) + 2*cubic)/((r+1)*(r+2)))
    if s <= 16:
        H = [p*p-s*q*q-q**4] + [-sq[r]/(r+1) for r in range(2*J+5)]
        assert H[0] > 0
        A = [sq[r]-v for r,v in enumerate(log2jet(H))]
        for j in range(J+1):
            if A[0] <= 0:
                break
            V = log2jet(A)
            D = V[0]-2*A[0]
            records[j].append((s, D, V[0]/(2*A[0])))
            A = [2*A[r]-v for r,v in enumerate(V)]
    q, p = (mp.polyval(c[::-1],h),
            mp.polyval([i*c[i] for i in range(order,0,-1)],h))
    s += h

print("grid [-12,16], step 1/8. j, eligible, D>0, max D @ s, max relative competition @ s, best k on m=4 grid")
for j, row in enumerate(records):
    if not row:
        continue
    sd, d, _ = max(row, key=lambda a:a[1])
    sr, _, r = max(row, key=lambda a:a[2])
    s4, _, r4 = max((a for a in row if int(8*a[0])%2 == 0), key=lambda a:a[2])
    print(j,len(row),sum(v>0 for _,v,_ in row),
          mp.nstr(d,10),float(sd),mp.nstr(r,10),float(sr),128+int(4*s4))
```
