```python
import hashlib, itertools, math, tempfile
from pathlib import Path

root = Path(tempfile.mkdtemp(prefix="ramsey104_"))
src = r'''
import itertools

def words(a,b):
    ans=[]
    for aa in itertools.combinations(range(a+b),a):
        w=['B']*(a+b)
        for i in aa: w[i]='A'
        free=matched=0
        for c in w:
            if c=='A': free+=1
            elif free: free-=1; matched+=1
        if matched==min(a,b): ans.append(''.join(w))
    return ans

def survivors(red, universe, k=10):
    # Bits index independent instances. L[h][i,j] starts at i, R at j,
    # uses h vertices in [i,j], and alternately takes opposite extremes.
    n=len(red)
    L=R=[[universe if i<=j else 0 for j in range(n)] for i in range(n)]
    for h in range(2,k+1):
        l=[[0]*n for _ in range(n)]
        r=[[0]*n for _ in range(n)]
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                l[i][j]=l[i][j-1] | (red[i][j] & R[i+1][j])
                r[i][j]=r[i+1][j] | (red[i][j] & L[i][j-1])
        L,R=l,r
    bad=0
    for i in range(n): bad |= L[i][-1] | R[0][i]
    return universe & ~bad

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

def census():
    for a,b in [(8,9),(9,8),(9,9)]:
        W=words(a,b); d=a+b
        assert len(W)==4862
        allw=(1<<len(W))-1
        A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
        red=[[0]*d for _ in range(d)]
        for i,j in itertools.combinations(range(d),2):
            red[i][j]=red[j][i]=allw & ~(A[i]&~A[j])
        for t in range((10 if d==17 else d)+1):
            order=list(range(d-t,d))+list(range(d-t))
            m=survivors([[red[i][j] for j in order] for i in order],allw)
            yield (a,b,t),[W[j] for j in bits(m)]
'''
(root/"core.py").write_text(src)
ns={}
exec(src,ns)
data=dict(ns['census']())
out=''.join(f'{a} {b} {t} {w}\n' for (a,b,t),ws in data.items() for w in ws)
(root/"branches.txt").write_text(out)
print("workspace",root)
print("cut = number of anchor neighbors preceding it in the ORIGINAL linear order")
for a,b in [(8,9),(9,8),(9,9)]:
    counts=[len(ws) for (aa,bb,t),ws in data.items() if (aa,bb)==(a,b)]
    print((a,b),"matching words",len(ns['words'](a,b)),"forced-red survivors by cut",counts,"sum",sum(counts))
print("branch file sha256",hashlib.sha256(out.encode()).hexdigest())

# Independent lower certificate: count individual paths, not just maximal lengths.
w=list(map(int,"100110203334353655666679899898"))
n=len(w)
blue=[[min((i-j)%11,(j-i)%11)>2 for j in w] for i in w]
L=R=[[int(i<=j) for j in range(n)] for i in range(n)]
for h in range(2,11):
    l=[[0]*n for _ in range(n)]; r=[[0]*n for _ in range(n)]
    for span in range(h-1,n):
        for i in range(n-span):
            j=i+span
            l[i][j]=l[i][j-1]+(not blue[i][j])*R[i+1][j]
            r[i][j]=r[i+1][j]+(not blue[i][j])*L[i][j-1]
    L,R=l,r
p=sum(row[-1] for row in L),sum(R[0])
cycles=sum(blue[i][j] and blue[j][k] and blue[k][l] and blue[l][i]
           for i,j,k,l in itertools.combinations(range(n),4))
print("lower witness",n,"edges",sum(map(sum,blue))//2,"ten-sets",math.comb(n,10),
      "red counts",p,"four-sets",math.comb(n,4),"blue count",cycles)
```
