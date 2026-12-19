```python
from collections import Counter, defaultdict, deque
from functools import cache

# Coordinates are (<alpha_1,p>, <alpha_2,p>), with alpha_1 short.
# Each entry is (positive root in simple roots, coroot in these coordinates).
# The first three coroots are long; the last three are short.
RB = (((1,0),(2,-3)), ((1,1),(-1,3)), ((2,1),(1,0)),
      ((0,1),(-1,2)), ((3,1),(1,-1)), ((3,2),(0,1)))
O = (0,0)
E = (1,0,0,1)
finite_suffix = (1,2)*3  # chronological order: rightmost letter acts first

def dot(a,p):
    return a[0]*p[0] + a[1]*p[1]

def step(i,p):
    x,y = p
    if i == 0: return (x,1-3*x-y)
    if i == 1: return (-x,y+3*x)
    return (x+y,-y)

@cache
def mul(A,B):
    a,b,c,d = A
    h,i,j,k = B
    return (a*h+b*j,a*i+b*k,c*h+d*j,c*i+d*k)

R = [(1-u*h,-u*j,-v*h,1-v*j) for (h,j),(u,v) in RB]
S = [R[5],R[0],R[3]]

# Breadth-first search gives shortest chronological words sending 0 to p.
short = {O:()}
queue = deque([O])
while queue:
    p = queue.popleft()
    if len(short[p]) == 60:
        continue
    for i in range(3):
        y = step(i,p)
        if y not in short:
            short[y] = short[p]+(i,)
            queue.append(y)

def word(p):
    return ''.join(map(str,reversed(finite_suffix+short[p])))

def regular(p):
    return all(dot(h,p) != 0 for h,_ in RB)

tot = Counter()
hist = [Counter(),Counter()]
best = {}
print("direction order:", [v for _,v in RB])
print("lambda : quotient size, zero count, zeros reaching positive, "
      "minimum positive upward neighbors (all / finite-regular)")
for n in range(1,7):
    for a in range(n+1):
        b = n-a
        top = (-a,-b)
        L = 10*a+6*b
        letters = finite_suffix + short[top]
        assert len(letters) == L+6
        A = E
        for i in short[top]:
            A = mul(S[i],A)
        assert A == E  # the quotient top is exactly t_{-lambda}

        # Subwords of the full reduced expression for w, independently
        # on the origin and on affine transformations (p,A): v -> p+A*v.
        D = {O:0}
        F = {(O,E):0}
        for i in letters:
            D1 = D.copy()
            for p,k in D.items():
                y = step(i,p)
                if k+1 < D1.get(y,10**9):
                    D1[y] = k+1
            D = D1
            F1 = F.copy()
            for (p,A),k in F.items():
                g = (step(i,p),mul(S[i],A))
                if k+1 < F1.get(g,10**9):
                    F1[g] = k+1
            F = F1
        assert max(D.values()) == L and all(k == len(short[p]) for p,k in D.items())
        assert len(F) == 12*len(D) and max(F.values()) == L+6
        assert F[top,(-1,0,0,-1)] == L+6

        C = {p:[] for p in D}
        up = {p:[] for p in D}
        for _,(u,v) in RB:
            lines = defaultdict(list)
            for x,y in D:
                lines[u*y-v*x].append((x,y))
            for line in lines.values():
                line.sort(key=D.__getitem__)
                assert len({D[p] for p in line}) == len(line)
                for j,p in enumerate(line):
                    C[p].append(len(line)-1)
                    up[p].extend(line[j+1:])
        q = {p:sum(C[p])-L for p in D}
        assert min(q.values()) >= 0
        assert all(sum(C[p])-len(up[p]) == D[p] for p in D)

        # Direct full-interval verification at EVERY maximal lift.
        # If r_{alpha,m} sends p to y then 2m=alpha(p)+alpha(y);
        # the bounds below therefore omit no left reflection.
        bounds = []
        for h,_ in RB:
            vals = [dot(h,p) for p in D]
            bounds.append(range(min(vals),max(vals)+1))
        for p in D:
            A = (-1,0,0,-1)
            for i in short[p]:
                A = mul(S[i],A)
            assert F[p,A] == D[p]+6
            full_degree = 0
            for j,(h,(u,v)) in enumerate(RB):
                B = mul(R[j],A)
                hp = dot(h,p)
                for m in bounds[j]:
                    k = m-hp
                    y = (p[0]+k*u,p[1]+k*v)
                    full_degree += ((y,B) in F)
            assert full_degree-(L+6) == q[p]

        # A shortest directed path to any positive vertex, if one exists.
        path = {}
        for p in sorted(D,key=D.__getitem__,reverse=True):
            if q[p] > 0:
                path[p] = (p,)
            else:
                tail = min((path[y] for y in up[p] if y in path),
                           key=lambda t:(len(t),t),default=None)
                if tail is not None:
                    path[p] = (p,)+tail
        eligible = [p for p in path if q[p] == 0]
        zeros = sum(k == 0 for k in q.values())
        minima = []
        for cls in (0,1):
            H = Counter()
            for p in eligible:
                if cls and not regular(p):
                    continue
                count = sum(q[y] > 0 for y in up[p])
                H[count] += 1
                score = (count,len(up[p]),L,a,b,p)
                if cls not in best or score < best[cls][0]:
                    rows = [(y,D[y],tuple(C[y]),q[y],word(y))
                            for y in sorted(set((p,)+path[p]+tuple(up[p])),
                                            key=lambda y:(D[y],y))]
                    best[cls] = (score,(a,b),word(top),path[p],tuple(up[p]),rows)
            hist[cls].update(H)
            minima.append(min(H,default=None))
        tot.update(tops=1,vertices=len(D),zeros=zeros,positive=len(D)-zeros,
                   eligible=len(eligible),full_interval_elements=len(F))
        print((a,b),":",len(D),zeros,len(eligible),minima)
print("totals",dict(tot))
for cls,label in enumerate(("all","finite-regular eta")):
    print(label,"histogram {positive upward neighbors: eligible vertices}",
          dict(sorted(hist[cls].items())))
    if cls in best:
        score,lam,w,path0,up0,rows = best[cls]
        print("best",label,"lambda",lam,"w",w,"eta",path0[0],"path",path0,
              "positive upward neighbors",score[0],"all upward neighbors",len(up0))
        print("point | minimal length | six counts | defect | maximal word | upward from eta")
        for y,k,c,d,v in rows:
            print(y,k,c,d,v,y in up0)
```
