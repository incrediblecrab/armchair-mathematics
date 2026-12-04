```python
from itertools import product, combinations_with_replacement, groupby
from collections import Counter, defaultdict
import numpy as np

n = 8
l0 = np.array([5,3,2,1,0,0,0,0])
width = np.array([2,2,1,1,1,0,0,0])

def array2(w, x):
    a = np.zeros((n,n), dtype=int)
    a[:,0] = x
    a[:,1] = w-a[:,0]
    return a

def slack(l, a):
    row, col = a.cumsum(1), a.cumsum(0)
    strict = l[:-1,None]-l[1:,None]+np.pad(row[:-1,:-1],((0,0),(1,0)))-row[1:]
    word = np.pad(col[:-1,:-1],((1,0),(0,0)))-col[:,1:]
    return np.r_[l[:-1]-l[1:], l[-1:], a.ravel(), strict.ravel(), word.ravel()]

Z = array2(2*width,[4,1,0,2,1,0,0,0])
S = slack(2*l0,Z)
base = []
for x in product(*(range(v+1) for v in width)):
    if sum(x)==4:
        a = array2(width,x)
        if min(slack(l0,a))>=0:
            base.append(a)
Y = [slack(l0,a) for a in base]
assert len(Y)==6 and min(S)>=0
# Rounding row 2 down and row 5 up gives a possible low-L certificate.
low = slack(l0,array2(width,[2,0,0,1,1,0,0,0]))

keys, inn, arr, gs = [], [], [], []
for p,q in product(range(9),repeat=2):
    for j in range(max(0,p+q-n),min(p,q)+1):
        l = (np.arange(n)<p).astype(int)
        a = np.zeros((n,n),dtype=int)
        a[list(range(j))+list(range(p,p+q-j)),range(q)] = 1
        g = slack(l,a)
        assert 0<=min(g) and max(g)<=2
        keys.append((p,q,j)); inn.append(l); arr.append(a); gs.append(g)

def mask(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def levels(v):
    assert max(v)<=3
    return tuple(mask(v>=t) for t in (1,2,3))

zero = (0,0,0)
def add(a,b):
    return (a[0]|b[0], a[1]|b[1]|(a[0]&b[0]),
            a[2]|b[2]|(a[1]&b[0])|(a[0]&b[1]))

def covers(a,b):
    return not ((b[0]&~a[0])|(b[1]&~a[1])|(b[2]&~a[2]))

G = [levels(g) for g in gs]

def tableaux(l,m,v,cap):
    cells = [(r,c) for r in range(n) for c in range(int(v[r]),int(l[r]),-1)]
    board, used = {}, [0]*n
    a = np.zeros((n,n),dtype=int)
    out = []
    def visit(i):
        if i==len(cells):
            assert list(m)==used
            out.append(a.copy())
            return
        r,c = cells[i]
        for k in range(board.get((r-1,c),-1)+1, min(r,board.get((r,c+1),n-1))+1):
            if used[k]>=m[k] or (k and used[k]>=used[k-1]):
                continue
            board[r,c]=k
            used[k]+=1; a[r,k]+=1
            visit(i+1)
            used[k]-=1; a[r,k]-=1
            del board[r,c]
            if cap and len(out)>=cap:
                return
    visit(0)
    return out

assert len(tableaux(l0,np.array([4,3,0,0,0,0,0,0]),l0+width,None))==6

# A successful positive repair contains a submultiset minimal for validity
# of Z+2*Delta. At that submultiset any low-L tableau, four base tableaux,
# or three collinear base tableaux exclude every further positive extension.
stats = Counter()
excluded_neg = 0
for h,g in enumerate(gs):
    if sum(np.all(y>=np.minimum(g,S//2)) for y in Y)>=4:
        excluded_neg += 1
        continue
    need = levels(g-S//2)
    seedneed = [levels(g-y) for y in Y]
    lowneed = levels(g-low)
    groups = defaultdict(list)
    for i,t in enumerate(G):
        sig = tuple(a&b for a,b in zip(t,need))
        if sig!=zero:
            groups[sig].append(i)
    sigs = list(groups)

    def verify(pos):
        size = len(pos)
        t = zero
        for i in pos:
            t = add(t,G[i])
        assert covers(t,need)
        if sum(covers(t,u) for u in seedneed)>=4:
            stats[size,"four shifted seeds"]+=1
            return
        if covers(t,lowneed):
            stats[size,"low rounding"]+=1
            return
        dl,da = -inn[h],-arr[h]
        for i in pos:
            dl=dl+inn[i]; da=da+arr[i]
        l = l0+dl
        w = Z+2*da
        m,v = w.sum(0)//2, l+w.sum(1)//2
        assert min(slack(2*l,w))>=0
        assert np.array_equal(2*m,w.sum(0)) and np.array_equal(2*(v-l),w.sum(1))
        ts = tableaux(l,m,v,4)
        if len(ts)>=4:
            stats[size,"four by LR rule"]+=1
            return
        ell = int(da[1:3,0].sum())
        if any(a[1:3,0].sum()<=ell for a in ts):
            stats[size,"low by LR rule"]+=1
            return
        assert len(ts)==3, ("unexpected unresolved minimal repair",keys[h],[keys[i] for i in pos],len(ts))
        if any(np.array_equal(2*ts[i],ts[(i+1)%3]+ts[(i+2)%3]) for i in range(3)):
            stats[size,"three collinear"]+=1
            return
        H2 = len(tableaux(2*l,2*m,2*v,None))
        assert H2>=7 and w[1:3,0].sum()==1+2*ell
        print("COUNTEREXAMPLE negative, positives:",keys[h],[keys[i] for i in pos])
        print("lambda,mu,nu:",l.tolist(),m.tolist(),v.tolist())
        print("exhaustive base:",[a.tolist() for a in ts])
        print("doubled witness:",w.tolist(),"L(delta):",ell,"H(2):",H2,flush=True)
        raise SystemExit

    def search(ids,t,start):
        if covers(t,need):
            for j in range(len(ids)):
                u = zero
                for i in ids[:j]+ids[j+1:]:
                    u=add(u,sigs[i])
                if covers(u,need):
                    return
            choices = [combinations_with_replacement(groups[sigs[i]],len(list(run)))
                       for i,run in groupby(ids)]
            for chunks in product(*choices):
                verify(tuple(i for chunk in chunks for i in chunk))
            return
        if len(ids)<3:
            for i in range(start,len(sigs)):
                u=add(t,sigs[i])
                if u!=t:
                    search(ids+(i,),u,i)

    search((),zero,0)

print("negative generators excluded without repair enumeration:",excluded_neg)
print("remaining negative generators:",len(keys)-excluded_neg)
print("minimal positive repair multisets by size and exclusion:",sorted(stats.items()))
print("All two-plus/one-minus and three-plus/one-minus translations covered.")
```
