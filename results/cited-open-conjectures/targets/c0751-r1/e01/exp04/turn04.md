```python
from itertools import combinations, product

# F9 = F3[t]/(t^2+t+2), encoded as a+3*b for a+b*t.
def enc(a,b): return a%3 + 3*(b%3)
def add(x,y): return enc(x%3+y%3, x//3+y//3)
def neg(x): return enc(-x%3, -(x//3))
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    a,b,c,d = x%3,x//3,y%3,y//3
    return enc(a*c+b*d, a*d+b*c-b*d)
inv = {a:next(b for b in range(1,9) if mul(a,b)==1) for a in range(1,9)}
t = 3
P = [(2,0),(t,1)]
for i in range(1,15):
    P.append(tuple(sub(mul(t,a),b) for a,b in zip(P[i],P[i-1])))
assert all(P[i]==P[i%5] for i in range(16)) and len(set(P[:5]))==5
print("Reduced footprint, indices 0..4, (constant,t) coefficients:",
      [tuple((a%3,a//3) for a in p) for p in P[:5]])

I = [i for i in range(15) if i%5]
J = I[3:]
E = [[e for e in combinations(I,2) if sum(e)%15==d] for d in range(15)]
assert all(sum(P[i]==P[j] for i,j in es)<=1 for es in E)
trees = [(i,i+5) for h in (1,2,3,4) for i in (h,h+5)]
print("Eight step-5 tree edges and their classes:", [(e,sum(e)%15) for e in trees])

def inc(e):
    i,j = e
    return [(int(h==j)-int(h==i))%3 for h in J]
def delta(e,c): return sub(P[e[1]][c],P[e[0]][c])
def eq(e,f,c):
    a,b = delta(e,c),delta(f,c)
    return [sub(mul(b,x),mul(a,y)) for x,y in zip(inc(e),inc(f))]

# Under ANY equal-slope pairing, the reduced equation for this edge
# is a unit multiple of its own incidence row.
for e in trees:
    for f in E[sum(e)%15]:
        if e==f: continue
        c = next(c for c in (0,1) if delta(f,c))
        assert [mul(inv[delta(f,c)],x) for x in eq(e,f,c)]==inc(e)

A = [e for e in E[0] if any(i%5==4 for i in e)]
B = [e for e in E[0] if e not in A]
assert len(A)==len(B)==3 and all(delta(e,1) for e in E[0])
print("Class 0 split:", A, B)
def det(rows):
    a = [v[:] for v in rows]
    v = 1
    for j in range(len(rows)):
        k = next((k for k in range(j,len(rows)) if a[k][j]),None)
        if k is None: return 0
        if k!=j:
            v = neg(v)
            a[j],a[k] = a[k],a[j]
        p = a[j][j]
        v = mul(v,p)
        for k in range(j+1,len(rows)):
            s = mul(a[k][j],inv[p])
            a[k] = [sub(x,mul(s,y)) for x,y in zip(a[k],a[j])]
    return v
dets = [[det([inc(e) for e in trees]+[eq(a,b,1)]) for b in B] for a in A]
assert all(v for row in dets for v in row)
print("All nine mixed-pair determinants, (constant,t) coefficients:",
      [[(v%3,v//3) for v in row] for row in dets])

# Directly test the translated-axis support obstruction on triangle lengths.
def compatible(a,b):
    s = set()
    for i,j in product(range(a),range(b)):
        s.symmetric_difference_update([i-j])
    return len({v%3 for v in s})==1
ok = {(a,b) for a,b in product(range(1,25),repeat=2) if compatible(a,b)}
survive = [w for w in product(range(1,25),repeat=3)
           if all((w[i],w[j]) in ok for i,j in combinations(range(3),2))]
print("Axis-length triples 1..24 surviving all three edge tests:",survive)
```
