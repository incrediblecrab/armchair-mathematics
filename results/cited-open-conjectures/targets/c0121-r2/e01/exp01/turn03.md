```python
from collections import defaultdict
from itertools import product
from math import comb

u=[1<<(8*j) for j in range(6)]
a,b,c,d,e,f=u
R=(a+e+d,a+e,a+c+f,b+d+f,e+d+f)
V=(a+e+d,a+e,a+c+f,2*e+d,2*e,e+c+f,b+d+f)
T=(e+d,e,2*d,d,c+f)
W=(a+c,c+e,b+d,b+e)
def mul(P,Q):
    H=defaultdict(int)
    for k,v in P.items():
        for w in Q: H[k+w]+=v
    return dict(H)
def unpack(k):
    return tuple((k//step)%256 for step in u)
def bn(n,k):
    return comb(n,k) if 0<=k<=n else 0

def check():
    # Test whether pairwise ratio interlacing can certify the four-shift sum.
    bad=[set() for _ in u]
    weakbad=[set() for _ in u]
    # Also test the two summands obtained by splitting Pascal in the bd term.
    bad2=[set() for _ in u]
    weakbad2=[set() for _ in u]
    tested=0; pascal_points=0
    for N in range(9):
      for r in range(N+1):
       for s in range(N-r+1):
        t=N-r-s; m=r+s
        P={0:1}
        for terms,p in ((R,r),(V,s),(T,t)):
            for _ in range(p): P=mul(P,terms)
        Z={k+w for k in P for w in W}
        four={k:tuple(P.get(k-w,0) for w in W) for k in Z}
        two={}
        for k,parts in four.items():
            A,B,C,D,E,F=unpack(k)
            x=A+B; h=x+C+E-m; L=m+C-F; i=h-L-1; v=L-A
            H=bn(r,F-C-B+1)*bn(N-F,D-N+h-2)
            # Pascal splits bd into C-1 and C; if h=1 its unsplit
            # contribution is covered by the numerator's original bd term.
            first=H*bn(t,i)*bn(h-2,C-1)*bn(s+1,v)*bn(x,A)
            second=H*bn(t+1,i)*bn(h-2,C)*bn(s,v)*bn(x-1,A)
            if x==0 or h<2:
                # Define the split on the boundary by assigning ac,ce to the
                # first group and be to the second; bd splits by C/(h-1).
                p,q,bpart,last=parts
                split=(bpart*C//(h-1)) if h>1 else 0
                first=p+q+split
                second=last+bpart-split
            assert first+second==sum(parts), (r,s,t,unpack(k),parts,first,second)
            two[k]=(first,second)
            pascal_points+=1
        for j,step in enumerate(u):
          for k,mid in four.items():
            if k-step not in four or k+step not in four: continue
            tested+=1
            for tab,fail,weak in ((four,bad[j],weakbad[j]),(two,bad2[j],weakbad2[j])):
                left,center,right=(tab[z] for z in (k-step,k,k+step))
                for i in range(len(center)):
                  for l in range(i+1,len(center)):
                    p=center[i]*center[l]
                    n1=left[i]*right[l]; n2=left[l]*right[i]
                    if n1>p: fail.add((i,l))
                    if n2>p: fail.add((l,i))
                    if n1+n2>2*p: weak.add((i,l))
    print("Pascal-verified coefficients:",pascal_points,"consecutive triples:",tested)
    for j in range(6):
        print("abcdef"[j],"four: failed ordered / symmetrized pairs",
              sorted(bad[j]),sorted(weakbad[j]),"two:",sorted(bad2[j]),sorted(weakbad2[j]))
check()
```
