```python
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
from hashlib import sha256

# Check for marginal coverage outside the >=10-benchmark pool. Use a
# conservative survival certificate, not an estimate of historical overlap:
# require an actual progression for EVERY normalized five-subset of span
# <=18, and avoid even the unconditionally placed shapes of all 24 old rows.
S = (0,1,3,8,46,51,53,54)
B = sum(1<<i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i)
def mask(I):
    return sum(1<<i for i in I)
def canonical(I):
    d = gcd(*(i-I[0] for i in I[1:]))
    v = tuple((i-I[0])//d for i in I)
    return min(v,tuple(v[-1]-i for i in v[::-1]))

witness = {}
for q in range(1,1025):
    rows = {}
    for x in range(9*q//4+6):
        y=x*x
        rows.setdefault(y%q,[]).append(y)
    for row in rows.values():
        lo=0
        for hi,y in enumerate(row):
            while y-row[lo]>18*q:
                lo+=1
            if hi-lo<4:
                continue
            for z in combinations(row[lo:hi],4):
                z=z+(y,)
                key=canonical(z)
                if key not in witness:
                    d=gcd(*(a-z[0] for a in z[1:]))
                    v=tuple((a-z[0])//d for a in z)
                    a,q0=(z[0],d) if key==v else (z[-1],-d)
                    assert all(isqrt(a+q0*i)**2==a+q0*i for i in key)
                    witness[key]=(a,q0)
print("short normalized quintuple classes with explicit witnesses:",len(witness))

old = [
(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
(1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52),
(2,13,18,31,53),(2,13,18,41,53),(2,13,27,41,53),(2,13,31,41,53),
(2,13,18,48,53),(1,12,22,51,53),(1,22,35,40,53),(2,13,18,31,52),
(2,13,31,46,53),(2,27,38,41,53),(1,12,15,51,53),(1,12,17,30,51),
(2,18,27,31,51),(5,22,35,40,53),(2,27,31,48,53),(1,12,37,40,52)]
def placements(v):
    for d in range(1,56//v[-1]+1):
        m=mask(d*i for i in v)
        for t in range(57-d*v[-1]):
            yield m<<t

sext=set()
for v in old:
    v=(0,)+v
    sext.update(placements(v))
    sext.update(placements(tuple(v[-1]-i for i in v[::-1])))
quints=set()
for v in combinations(range(1,19),4):
    if gcd(*v)!=1:
        continue
    v=(0,)+v
    if canonical(v) not in witness:
        quints.update(placements(v))

# For k hits forbid every stepped window of length L or less. The
# conservative length-54 cut (no twelve) also bypasses tie rigidity.
windows={}
for k,L in [(4,4)]+[(k,((3*k-(2 if k%2 else 1))**2-1)//24)
                      for k in range(5,12)]+[(12,54)]:
    for d in range(1,56//(k-1)+1):
        for t in range(57-(k-1)*d):
            w=mask(range(t,min(57,t+L*d),d))
            windows[w]=min(k-1,windows.get(w,99))

full=(1<<57)-1
out=[]
for shift in range(3):
    A=mask(i+shift for i in S)
    ban={}
    impossible=False
    for blocks in (quints,sext):
        for w in blocks:
            z=w&~A
            if not z:
                impossible=True
                break
            if z.bit_count()>5:
                continue
            last=1<<(z.bit_length()-1)
            ban[z^last]=ban.get(z^last,0)|last

    win={}
    for w,c in windows.items():
        c-=(w&A).bit_count()
        z=w&~A
        if c<0:
            impossible=True
        elif c<min(5,z.bit_count()):
            win[z]=min(c,win.get(z,99))
    cap=[0]*5
    contains=[0]*57
    for j,(z,c) in enumerate(win.items()):
        bit=1<<j
        cap[c]|=bit
        while z:
            b=z&-z
            contains[b.bit_length()-1]|=bit
            z-=b

    def visit(h,left,choices,subs,cap):
        while choices.bit_count()>=left:
            b=choices&-choices
            choices-=b
            inc=contains[b.bit_length()-1]
            if cap[0]&inc:
                continue
            if left==1:
                out.append(A|h|b)
                continue
            new=tuple(s|b for s in subs)
            nxt=choices
            for s in new:
                nxt &= ~ban.get(s,0)
            cap2=[(c&~inc)|((cap[i+1]&inc) if i<4 else 0)
                  for i,c in enumerate(cap)]
            visit(h|b,left-1,nxt,subs+new,cap2)
    before=len(out)
    if not impossible:
        visit(0,5,full&~A&~ban.get(0,0),(0,),cap)
    print("shift",shift,"conservatively certified marginal survivors",len(out)-before)

assert len(set(out))==len(out)
for h in out:
    I=[i for i in range(57) if h>>i&1]
    assert len(I)==13 and all((h&w).bit_count()<=c for w,c in windows.items())
    assert all(w&h!=w for w in sext)
    assert all(k in witness for z in combinations(I,5)
               if (k:=canonical(z))[-1]<=18)
print("count and benchmark overlaps:",len(out),sorted(Counter((h&B).bit_count() for h in out).items()))
print("digest LE64 sorted:",sha256(b''.join(h.to_bytes(8,'little') for h in sorted(out))).hexdigest())
if out:
    h=min(out)
    I=tuple(i for i in range(57) if h>>i&1)
    print("sample mask:",I)
    print("its short-class witnesses (normalized indices: (start,step)):",
          {k:witness[k] for k in sorted({canonical(z) for z in combinations(I,5)})
           if k[-1]<=18})
```
