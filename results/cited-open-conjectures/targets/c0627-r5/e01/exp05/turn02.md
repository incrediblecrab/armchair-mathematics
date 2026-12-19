```python
from itertools import product
from collections import Counter
import numpy as np

T = [(a,b,15-a-b,c,h) for a,b in product(range(1,8), repeat=2)
     if 1 <= 15-a-b <= 7 for c in range(2,7) for h in range(8)]
L = np.zeros((len(T),8,16), dtype=np.uint8)
powers, reflected = [], []
keep = sum(255 << (16*j) for j in range(121))

def powers_of(U,n):
    out = [1]
    for _ in range(n):
        w = 0
        for p in U:
            w |= out[-1] << p
        out.append((w | (w >> 8)) & keep)
    return out

for i,(a,b,d,c,h) in enumerate(T):
    U = [set() for _ in range(8)]
    for x,y,z in product(range(a+1),range(b+1),range(d+1)):
        delta,j,v = (x-y+c*z)%8,x+y+z,(y+h*z)%8
        U[delta].add(16*j+v)
        L[i,delta,j] |= 1 << v
    powers.append(list(zip(*(powers_of(u,8) for u in U))))
    reflected.append(list(zip(*(powers_of(
        [16*(15-p//16)+(-(p%16))%8 for p in u],4) for u in U))))

for r in (5,7,9):
    for n in range(1,r//2+1):
        m = r-n
        # The second block encodes (15n-J,-v); translate it to (8r-J,-v).
        R = [tuple(w << (16*(8*r-15*n)) for w in p[n]) for p in reflected]
        R0 = [u[0] for u in R]
        fails0, failsall, example = 0,0,None
        for i,p in enumerate(powers):
            A = p[m]
            w = A[0]
            for j,v in enumerate(R0):
                if w & v or i == j:
                    continue
                fails0 += 1
                if not any(A[k]&R[j][k] for k in range(1,8)):
                    failsall += 1
                    if example is None:
                        example = (m,T[i],n,T[j])
        print("two distinct types", (m,n), "tested",len(T)*(len(T)-1),
              "no delta=0",fails0,"no delta at all",failsall,"example",example)

# Stronger mixed-type test: partition into pairs of sites and one singleton.
# Each pair must supply exactly 16 terms, the singleton exactly 8.
# A signature has one tag-residue byte per common delta. Supersets can
# be discarded when searching for a failure, since tag addition is monotone.
lut = np.zeros((256,256),dtype=np.uint8)
s = np.arange(256,dtype=np.uint16)
for a in range(1,256):
    b = a & -a
    k = b.bit_length()-1
    lut[a] = lut[a-b] | (((s << k) | (s >> (8-k))) & 255).astype(np.uint8)

def packed(a):
    return np.ascontiguousarray(a).view('<u8').ravel()

def unpack(nums):
    return np.array(nums,dtype='<u8').view(np.uint8).reshape(-1,8)

def minimal(nums):
    ans = []
    for w in sorted(nums,key=lambda w:(w.bit_count(),w)):
        if not any(w & u == u for u in ans):
            ans.append(w)
    return ans

single = minimal(set(map(int,packed(L[:,:,8]))))
pair_raw = set()
for i in range(len(T)):
    out = np.zeros((len(T)-i,8),dtype=np.uint8)
    for j in range(1,16):
        out |= lut[L[i,:,j], L[i:,:,16-j]]
    pair_raw.update(map(int,np.unique(packed(out))))
pair = minimal(pair_raw)
print("8-term singleton minimal signatures",len(single),
      "16-term pair distinct/minimal",len(pair_raw),len(pair),flush=True)

def neg(w):
    return sum(1 << (8*d+(-v)%8) for d in range(8) for v in range(8)
               if w >> (8*d+v) & 1)

singneg = [neg(w) for w in single]
P = unpack(pair)
curr = pair
seen = {frozenset(curr):1}
for npairs in range(2,10):
    if len(pair)*len(curr)>12000000:
        print("signature product cap",len(pair),len(curr))
        break
    nxt = set()
    for x in unpack(curr):
        nxt.update(map(int,np.unique(packed(lut[P,x]))))
    if len(nxt)>120000:
        print("signature minimization cap",npairs,len(nxt))
        break
    curr = minimal(nxt)
    bad = sum(not (x&y) for x in curr for y in singneg)
    print("r",2*npairs+1,"distinct/minimal even-block signatures",
          len(nxt),len(curr),"incompatible minimal (even block,singleton)",bad,
          flush=True)
    key = frozenset(curr)
    if key in seen:
        print("exact minimal-signature recurrence repeats at pair counts",
              seen[key],npairs)
        break
    seen[key]=npairs
```
