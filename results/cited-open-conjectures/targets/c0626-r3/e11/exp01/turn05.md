```python
import numpy as np
from collections import Counter
import zlib, base64

# Columns 5--10 of the systematic representatives from turn 4.
reptext = """
0 0 0 0 0 80;0 0 0 0 1 79;0 0 0 0 2 78;0 0 0 0 4 76;0 0 0 0 8 72;0 0 0 0 14 66
0 0 0 1 1 78;0 0 0 1 2 80;0 0 0 1 3 76;0 0 0 1 4 75;0 0 0 1 6 73;0 0 0 1 7 72;0 0 0 1 8 74;0 0 0 1 12 67;0 0 0 1 13 66
0 0 0 2 4 77;0 0 0 2 6 72;0 0 0 2 7 74;0 0 0 2 12 66;0 0 0 2 13 68;0 0 0 4 5 74;0 0 0 4 10 66;0 0 0 4 13 63;0 0 0 4 14 65;0 0 0 4 20 59;0 0 0 4 26 62;0 0 0 8 14 70;0 0 0 8 23 61;0 0 0 13 32 38
0 0 1 1 7 74;0 0 1 2 2 78;0 0 1 2 4 76;0 0 1 2 6 74;0 0 1 2 7 73;0 0 1 2 12 68;0 0 1 3 5 74;0 0 1 3 19 57;0 0 1 3 26 62;0 0 1 4 5 73;0 0 1 4 6 78;0 0 1 4 7 80;0 0 1 4 10 68;0 0 1 4 12 63;0 0 1 4 13 65;0 0 1 4 18 57;0 0 1 4 19 59;0 0 1 4 25 62
0 0 1 6 12 70;0 0 1 6 18 55;0 0 1 6 23 62;0 0 1 7 12 69;0 0 1 7 13 71;0 0 1 7 19 56;0 0 1 7 21 60;0 0 1 7 22 62;0 0 1 8 21 62;0 0 1 12 15 61;0 0 1 12 17 62;0 0 1 12 30 37;0 0 1 26 42 50
0 0 2 4 5 72;0 0 2 4 6 80;0 0 2 4 7 79;0 0 2 4 10 67;0 0 2 4 12 65;0 0 2 4 14 63;0 0 2 4 18 59;0 0 2 4 19 58;0 0 2 4 24 62;0 0 2 4 25 61;0 0 2 6 13 71;0 0 2 6 18 54;0 0 2 6 19 56;0 0 2 6 22 62;0 0 2 7 12 71;0 0 2 7 21 62;0 0 2 12 15 60;0 0 2 12 16 62;0 0 2 12 30 36;0 0 2 12 31 38;0 0 2 24 43 50;0 0 2 25 42 50
0 0 4 5 10 64;0 0 4 5 12 71;0 0 4 5 19 55;0 0 4 5 21 62;0 0 4 10 13 56;0 0 4 10 14 55;0 0 4 10 16 62;0 0 4 10 17 61;0 0 4 10 24 78;0 0 4 10 25 80;0 0 4 10 26 79;0 0 4 10 28 41;0 0 4 10 30 36;0 0 4 10 31 38;0 0 4 13 20 73;0 0 4 13 23 79;0 0 4 13 32 43;0 0 4 14 23 78;0 0 4 20 36 50;0 0 4 22 37 47;0 0 4 23 36 47;0 0 4 23 39 53;0 0 4 26 37 52;0 0 13 31 77 79;0 0 13 41 69 77;0 0 14 32 76 78
0 1 2 4 5 74;0 1 4 5 10 63;0 1 4 5 18 55;0 1 4 6 7 74;0 1 4 7 19 61;0 1 4 10 13 55;0 1 6 12 15 55;0 1 7 12 25 74;0 1 14 40 71 77;0 2 4 5 6 75;0 2 4 5 10 65;0 2 4 5 12 69;0 2 4 5 18 54;0 2 4 5 19 56;0 2 4 5 21 60;0 2 4 7 10 69;0 2 4 7 14 68;0 2 4 7 18 61;0 2 4 7 21 58;0 2 4 10 13 54;0 2 4 10 15 61;0 2 4 10 26 80;0 2 4 10 28 39;0 2 4 10 30 37;0 2 4 12 19 73;0 2 4 12 21 80;0 2 4 12 31 43;0 2 4 18 36 50;0 2 4 23 36 45;0 2 4 25 36 52;0 2 12 15 36 51;0 2 12 39 70 77
0 4 5 10 15 58;0 4 5 10 21 79;0 4 5 12 16 55;0 4 5 12 19 79;0 4 5 12 21 77;0 4 5 12 22 76;0 4 5 12 31 40;0 4 5 19 36 46;0 4 5 20 36 45;0 4 5 21 36 53;0 4 10 12 13 80;0 4 10 13 14 78;0 4 10 13 30 35;0 4 10 13 39 53;0 4 10 17 37 51;0 4 10 28 78 80;0 4 10 30 76 80;0 4 10 31 56 63;0 4 10 31 77 78;0 4 10 43 63 80;0 4 13 40 65 78;0 8 14 38 64 79;0 8 14 38 66 77;0 8 20 40 56 79;0 8 20 40 60 72;0 14 32 42 53 71
1 3 9 27 80 80;1 7 19 41 55 80;1 7 20 38 56 72;1 8 14 32 73 75;2 4 5 18 36 45;2 4 14 32 72 79;4 10 16 42 58 79;8 14 16 20 22 78
"""
reps=np.array(list(map(int,reptext.replace(";"," ").split())),dtype=np.uint8).reshape(174,6)
print("representatives packed",base64.b85encode(zlib.compress(reps.tobytes(),9)).decode())
p=3**np.arange(6)
b=(np.arange(729)[:,None]//p%3).astype(np.int16)
u=b[:81,:4]
f=b[b.sum(1)%3==0]
minus=(-u%3)@p[:4]
lhs=np.arange(81)<minus
def evaluate(rep):
    A=(rep.astype(int)[None,:]//p[:4,None]%3).astype(np.int16)
    A[:,-1]+=3*((-(1+A.sum(1))//3)%3)
    assert np.all((1+A.sum(1))%9==0)
    ua=u@A
    # Each row represents a ternary coset (0,b)+W; its entries are
    # the digit sums of all 81 members, not merely their Hamming weights.
    wt=((ua[None,:,:]+b[:,None,:])%3).sum(2)+u.sum(1)
    mask=np.bitwise_or.reduce(1<<wt,axis=1)
    assert not mask[0]&(1<<15)
    target=(45-wt[0])//3
    synd=((ua[:,None,:]//3+f[None,:,:])%3)@p
    avoid=((mask[synd]>>target[:,None])&1)==0
    negf=np.argsort(np.argsort(((-f)%3)@p))
    assert np.all(f[negf]==(-f)%3)
    pairs=(avoid & avoid[minus][:,negf]).sum(1)[lhs]
    # Full-layer sufficient certificate independent of F: in each low
    # coset choose low digits so EVERY compatible high coset hits H.
    goodH=np.array([np.all((mask[b.sum(1)%3==h%3]>>h)&1) for h in range(21)])
    low=wt[b.sum(1)%3==1]
    assert np.all((40-low)%3==0)
    missing=(~goodH[(40-low)//3].any(1)).sum()
    return int(pairs.min()), int(missing), tuple(sorted(goodH.nonzero()[0]))
stats=[evaluate(r) for r in reps]
print("classes with an impossible +/- lift condition",sum(m==0 for m,k,h in stats))
print("classes proving universal 40-layer coverage in the free quotient",sum(k==0 for m,k,h in stats))
print("joint (survives +/- test, certified full 40-layer):",Counter((m>0,k==0) for m,k,h in stats))
res=[(i,m,k,h) for i,(m,k,h) in enumerate(stats) if m and k]
print("unresolved (class, smallest pair domain, uncertified low cosets, full high weights):",res)
print("survives core-only pair test:",[(i,m) for i,(m,k,h) in enumerate(stats) if m])
```
