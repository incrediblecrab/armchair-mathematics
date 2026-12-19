```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import lcm
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

N = 495766656000
I = np.arange(276, dtype=np.uint16)
code = [0]
for j in range(12):
    code += [v ^ (0xae3 << j) for v in code]
blocks = sorted(v for v in code if v.bit_count() == 7)
P = np.array([[1-2*((v>>i)&1) for i in range(23)] for v in blocks], dtype=np.int16)
Q = np.ones((276,276), dtype=np.int16)
Q[:23,23:], Q[23:,:23], Q[23:,23:] = P.T, P, (P@P.T-3)//4
np.fill_diagonal(Q,5)
assert np.array_equal(Q@Q,60*Q)
def extend(b):
    b = np.array(b)
    v = np.sign(Q[b[0],b])[:,None] * Q[b]
    tab = {tuple(x*np.sign(x[0])):j for j,x in enumerate(v.T)}
    assert len(tab)==276
    return np.array([tab[tuple(x*np.sign(x[0]))] for x in Q[:23].T], dtype=np.uint16)
gs = [extend(b) for b in (
    [(i+1)%23 for i in range(23)], [2*i%23 for i in range(23)],
    [0,1,3,18,21,4,12,11,14,17,7,10,22,13,15,8,16,19,2,9,20,5,6],
    [23,0,180,26,258,35,27,47,242,52,128,45,269,44,189,91,184,141,225,82,168,218,253]
)]
letter=dict(zip("abcd",gs))
letter.update({k.upper():np.argsort(v).astype(np.uint16) for k,v in list(letter.items())})
def word(w):
    a=I
    for ch in w:a=a[letter[ch]]
    return a
def power(a,k):
    b=I
    while k:
        if k&1:b=b[a]
        a=a[a];k//=2
    return b
def shape(a):
    p=a.tolist();seen=bytearray(276);out=[]
    for i in range(276):
        if not seen[i]:
            j=i;u=0
            while not seen[j]:seen[j]=1;j=p[j];u+=1
            out.append(u)
    return tuple(sorted(out))
rows = """
30 bdcadbbbaccddcaadcbadadd 1
24 cabdacbacadabbabdaa 1
24 acdbaccabdbcbcccbbcadbdabadbda 1
23 bccdababcabbbabadccaa 1
23 bacadda 1
22 ccbbccbcdc 1
22 abcdcdabadccdaabccbdcabaaaaca 1
21 cadabcdcbddbbbbaaadacdadbcadaa 1
20 dbadddcdabbaaabbbacca 1
20 cccdaaac 1
18 abcada 1
15 ccddbdbbbcabbc 1
30 ccbabddbdacbbbbdccdaad 1
14 adbdbbadcbacaadcbbadbbbbbbdda 1
36 bcddbbcbbbdcacaba 1
144 cabbbdcadcdaaacbbccaad 1
48 acdbaccabdbcbcccbbcadbdabadbda 2
22 dbaaaadabdaa 1
22 ddcdbdabbabdcccbccddccaa 1
60 dbadddcdabbaaabbbacca 2
20 daddcaaddddbdbdaba 1
81 ccbcbaaaacbaccddcdcdccaabaadcab 1
162 abcada 2
192 cabdacbacadabbabdaa 3
192 acdbaccabdbcbcccbbcadbdabadbda 3
32 cdcbdbadd 1
42 cadabcdcbddbbbbaaadacdadbcadaa 3
216 bcddbbcbbbdcacaba 2
1296 abcada 3
4320 acdbaccabdbcbcccbbcadbdabadbda 4
108 acbaddbdacdcadbcccbaccddda 1
72 cbadbacbbbbcbacbabcb 1
300 ccddbdbbbcabbc 3
1500 ccbabddbdacbbbbdccdaad 3
23040 dbadddcdabbaaabbbacca 5
1536 acdbaccabdbcbcccbbcadbdabadbda 6
29160 ccddbdbbbcabbc 5
349920 acdbaccabdbcbcccbbcadbdabadbda 8
4536 cadabcdcbddbbbbaaadacdadbcadaa 7
2903040 acdbaccabdbcbcccbbcadbdabadbda 12
190080 daddcaaddddbdbdaba 5
495766656000 a 23
"""
Z={};S={};buckets=defaultdict(list);cert={}
for j,line in enumerate(rows.strip().splitlines(),1):
    z,w,k=line.split();p=power(word(w),int(k))
    Z[j]=int(z);S[j]=shape(p);buckets[S[j]].append(j);cert[j]=(w,int(k))
omitted={j for j,s in S.items() if 1 not in s}
assert omitted=={2,4,5,8,11,12,23,29,32,39}
assert sum(N//z for z in Z.values())==N
# Replace a proven representative only when cycle shape identifies a single
# G-class in the complete parent list. Keep the two 23-classes as a pair.
def cost(wk):
    w,k=wk
    return (len(w)+(k!=1), len(w), k, w)
for length in range(1,6):
    for chars in product("abcd",repeat=length):
        w="".join(chars);p=word(w);s=shape(p);o=lcm(*s)
        for k in range(1,o):
            if o%k or not any(cost((w,k))<cost(cert[j]) for j in omitted):continue
            u=shape(power(p,k));ids=buckets[u]
            if len(ids)==1 and ids[0] in omitted and cost((w,k))<cost(cert[ids[0]]):
                cert[ids[0]]=(w,k)
assert S[4]==S[5]==shape(gs[0])
assert 23*11==253 and 11%2==1  # Inversion is absent in N_G(C23)/C_G(C23).
print("Minimum certificate [class, order, centralizer, word, exponent]:")
for j in sorted(omitted-{4,5}):
    w,k=cert[j]
    assert shape(power(word(w),k))==S[j]
    print(j,lcm(*S[j]),Z[j],w,k)
print("{4,5}, in unspecified order:",23,23,"a and A")

hwords=["b","c","da","AADCdcbd"]
H=PermutationGroup([Permutation(word(w).tolist()) for w in hwords])
assert all(word(w)[0]==0 for w in hwords) and H.order()==N//276
hist=Counter()
for j,s in S.items():hist[s.count(1)]+=N//Z[j]
assert sum(hist.values())==sum(f*m for f,m in hist.items())==N
assert hist[0]==158406494400
print("McL:2 stabilizer words",hwords,"fixed-point histogram",sorted(hist.items()))

# Collate the class-fusion outputs by maximal-subgroup index; use the
# computed order and class count as independent keys, not just the name.
rows2=[
 ("McL:2",1796256000,276,33,158406494400),
 ("HS",44352000,11178,24,282135206000),
 ("U4(3).2^2",13063680,37950,44,318727471104),
 ("M23",10200960,48600,17,307539416954),
 ("N(3^5)",3849120,128800,37,228394078704),
 ("C(2A)",2903040,170775,43,229464990720),
 ("U3(5):S3",756000,655776,29,272003540400),
 ("N(3 with 6 fixed points)",699840,708400,54,263565342720),
 ("N(2^4)",322560,1536975,25,372169167104),
 ("L3(4).D12",241920,2049300,28,316777954304),
 ("C(2B)",190080,2608200,30,344284776704),
 ("N(pure 2A four-group)",27648,17931375,45,391509863424),
 ("N(fixed-point-free 3)",9072,54648000,33,373935066624),
 ("N(pure 2B four-group)",1440,344282400,28,408258706304)]
assert len({r[2] for r in rows2})==len(rows2)
for label,h,n,k,D in rows2:
    assert h*n==N and 325*D>89*N
    print(label,n,k,D,Fraction(D,N))
m=min(row[-1] for row in rows2)
assert m==hist[0]==sum(N//Z[j] for j in omitted)
print("minimum",Fraction(m,N),"exact excess",Fraction(m,N)-Fraction(89,325),
      "integer gap",325*m-89*N)
```
