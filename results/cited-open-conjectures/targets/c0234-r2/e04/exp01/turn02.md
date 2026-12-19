```python
from itertools import product
import numpy as np

def tables(q):
    S = range(q)
    def mul(a,b):
        if q == 5: return a*b % 5
        a2 = (a << 1) ^ (7 if a & 2 else 0)
        return (a if b & 1 else 0) ^ (a2 if b & 2 else 0)
    A = np.array([[a^b if q==4 else (a+b)%5 for b in S] for a in S], dtype=np.uint8)
    M = np.array([[mul(a,b) for b in S] for a in S], dtype=np.uint8)
    N = [next(b for b in S if A[a,b]==0) for a in S]
    I = [0]+[next(b for b in S if M[a,b]==1) for a in range(1,q)]
    return A,M,N,I

def certificate(q,c):
    A,M,N,I=tables(q)
    A=A.tolist(); M=M.tolist()
    n=len(c); k=2*n-4
    def path(edges):
        g=f=[1]
        for a in edges:
            h=f+[0]*max(0,len(g)+1-len(f))
            for j,b in enumerate(g,1): h[j]=A[h[j]][M[a][b]]
            g,f=f,h
        return f
    coeff=path(c[:-1])
    for j,b in enumerate(path(c[1:-2]),1): coeff[j]=A[coeff[j]][M[c[-1]][b]]
    assert coeff==[1]+[0]*(n//2)
    w=[1]
    for a in c[:-1]: w.append(I[M[a][w[-1]]])
    assert c[-1]==N[I[M[w[-1]][w[0]]]]
    L=[0]*(k+1); R=L.copy(); seen=[set(),set()]
    for j,a in enumerate(w+[N[b] for b in w]):
        v=(L,R)[j%2]
        seen[j%2].add(tuple(v))
        v[0]=A[v[0]][a]
        for i in range(2,k+1):
            t=M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]]
            v[i]=A[t][N[(R,L)[j%2][i]]]
            if j%2==0 and i==2: L[1]=L[2]
        assert L[1]==L[2] and R[1]==0 and all(
            A[L[i]][R[i]]==(M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]])
            for i in range(2,k+1))
    assert not any(L+R) and [len(s) for s in seen]==[n,n]
    return ''.join(map(str,c)),''.join(map(str,w))

def search(q,n,free=None):
    # F,G and H,J are consecutive path polynomials on vertices starting
    # at 1 and 2, respectively, in the matching-size variable T.
    A,M,N,I=tables(q); S=range(1,q); b=2 if q==4 else 4
    assert b*(n//2+1)<=64
    lo=0x5555555555555555; hi=lo<<1
    ones=0x1111111111111111
    def add(a,h):
        if q==4: return a^h
        v=a+h
        return v-5*(((v+3*ones)&(8*ones))>>3)
    def times(s,a):
        if s==1: return a
        if q==4:
            d=((a&lo)<<1)^(a&hi)^((a&hi)>>1)
            return d if s==2 else a^d
        d=add(a,a)
        return d if s==2 else add(a,d) if s==3 else add(d,d)
    def init():
        one=np.ones(1,dtype=np.uint64)
        return one,one,one,one*0,np.uint8([1]),np.uint8([N[1]])
    def grow(state, digits, pos):
        f,g,h,j,s,r=state
        rows=[(add(f,times(a,g)<<b),f,add(h,times(a,j)<<b),h,
               A[a,s],M[I[a] if pos%2 else a,r]) for a in digits]
        return tuple(np.concatenate(t) for t in zip(*rows))
    exhaustive=free is None
    if exhaustive: free=n-3
    fixed=(1,)*(n-3-free)
    base=init()
    for pos,a in enumerate(fixed,1): base=grow(base,[a],pos)
    width=min(free,11 if q==4 else 9)
    dep=surv=hits=deph=prefixes=0; witness=None
    for extra in product(S,repeat=free-width):
        state=base
        for pos,a in enumerate(extra,len(fixed)+1): state=grow(state,[a],pos)
        for pos in range(n-2-width,n-2): state=grow(state,S,pos)
        f,g,h,j,total,ratio=state
        prefixes+=len(f)
        dep+=int(np.count_nonzero((total==0)&(ratio==N[1])))
        basepoly=add(f,h<<b); u=add(g,j<<b)<<b; v=f<<b
        for x,y in product(S,repeat=2):
            mask=(ratio==M[y,I[x]]) & (total==N[A[x,y]])
            surv+=int(np.count_nonzero(mask))
            ok=(add(add(basepoly[mask],times(x,u[mask])),times(y,v[mask]))==1)
            cnt=int(np.count_nonzero(ok)); hits+=cnt
            if y==N[x]: deph+=cnt
            if cnt and witness is None:
                ix=int(np.flatnonzero(mask)[np.flatnonzero(ok)[0]])
                tail=[]
                for _ in range(width):
                    ix,d=divmod(ix,q-1); tail.append(1+d)
                c=fixed+extra+tuple(tail)+(x,y,1)
                witness=certificate(q,c)
        if not exhaustive and witness is not None: break
    print("q n exhaustive prefixes dependent survivors hits dependent_hits (c,w):",
          q,n,exhaustive,prefixes,dep,surv,hits,deph,witness,flush=True)

for q,n in [(4,8),(5,8),(4,14),(5,14),(4,16),(4,18),(5,16)]:
    search(q,n)
for q,ns in [(4,(20,22,24,26,28,30,32,34,36,38)),(5,(18,20,22,24,26,28,30))]:
    for n in ns: search(q,n,min(11 if q==4 else 9,n-3))
```
