```python
import base64, json, zlib
from itertools import product
from math import comb, prod
import numpy as np
from sympy import Matrix

payload = r"""c-pO3ZIa_U2)q!lN}%tvq~`wD*lr{{nXDzdw%!ldWD*)0XpsDRy@CW$iPFWYB$cMptEd*STz=%mUrmx^X`)fIiWP}nQjlblRVu#^KQMg_PYJ#hACntL`fci-jGwI$p5ZaW4B!Csh|dwfF)UHmJ{(?BJ06(*r*5pb#`V*9LG)MJV0Cb|F45l1;V*Y7<(&dOu|O7PI>l4c#0Vd$DSVlpDQ<~;C&=_*h2O!2<&RSJoAl^abRW&6MQQk=NFzy*Ertg~3&Jsh0+JQb-XBD{V#I8!WDnTkxHH4{i&Jz~MPM^?RhE|Z0t-~DFm;p+v|~H;rHr0{O&__WBOUl^Osdl%JO;Q7@EPDVz-yqs*r58=B-k-FgEKnAGrsYGEvTzelWZhxBYDC$rbW(btY#Ji=l?b7lqD5`cv6!D<ps`LW<x%iR3c~TnFE`o|H6dgfWP3$nF|pr$Q<}JlP9%xws8s_e6cdTYzPS-b2jnxx3c0;VfZwMKg3>`kF@L{o_`Hd{XP6{?G3~nuyXL;5z5Lldr!6M4Zt@?Jl16CdphfRyR!B&VhtVS+YOfwd&NJTe~TNydZh2|zs6w!a9OdUD2+))%IPEJzm2PpMR)spZ;Zu8D%}Qm%(3x&xdc=W;8$nEj(eTkm8JKIL-Ru00~RB?1dJs>%v?>GRgTLPV81lJ1kl>Xsmo+pwv{5%TmPf1zAun;Tug7eSM-<l?Am#5d(-Thy&6w6d>8u$FiM&Rfc)VB>uC#!2OR<m7h~E3+<k8op!X3PrSFuQtMx92X$|rUF}eE~uMv4F&s)~R6b6h#-2$-dx!=1~gzL+$<x@uE)Ggyyf%92gyN2}lYR*2%`v`sBg^<A@RN52s+{fsH1a~ktu%$KR+(SdzHk-Wa+XX_$ENI&y{0^DMLB`7oTfL8QsvCc_*$5DCf`C)0C+Z2U4}rS`(^}+xrokX>-pCk3Yk3Ip%W<6-;Uxld4<*eI&G)g^wgZ&o#{WR&2cnKT(Ru5`-0~iB5yA8x!sW>q0Zv99(UuUb98_ygIfcTTdEGT6`D@5H5dH4Ujx>9UU`J>j+hatV%l{5hPfF*$-SuS3oy#P)x9qoJ-g-ZDc)VimAjjC6%^A7H)U#G4%v91H2Fof8YGvrxuhnq_Id4IJZ*Irj?}~PA&>^k*BuYKcKy-;XLyxX8KYsw>BxVN"""
rows = [rep if x < 0 else rep+[512+x]
        for rep,xs in json.loads(zlib.decompress(base64.b85decode(payload))) for x in xs]
row = np.array(rows[251])
m = np.array([8]*9+[5,5,3])
assert sum(m)==85 and np.array_equal(m//3, 2-row//256)
p3 = 3**np.arange(5)
V = np.arange(243)[:,None]//p3%3
G = (V[row%256]+3*V[:12])%9
G = (G-G[0])%9
assert len(set(map(tuple,G)))==12
print("row 251 translated mod-9 columns:",G.tolist(),"multiplicities:",m.tolist())

# Count directly from the indexed generating function, without a kernel chart.
p9 = 9**np.arange(5)
def half(ix):
    a = tuple(map(int,m[ix]))
    X = np.indices(tuple(v+1 for v in a),dtype=np.int16).reshape(6,-1).T
    length = X.sum(1)
    group = (X@G[ix]%9)@p9
    weight = np.ones(len(X),dtype=np.int64)
    for j,v in enumerate(a):
        weight *= np.array([comb(v,k) for k in range(v+1)])[X[:,j]]
    C = np.zeros((sum(a)+1,9**5),dtype=np.int64)
    np.add.at(C,(length,group),weight)
    assert int(C.sum())==2**sum(a) and sum(a)<63
    return C

A,B = half(slice(0,6)),half(slice(6,12))
neg = (-(np.arange(9**5)[:,None]//p9)%9)@p9
coefficient = 0
for l in range(max(0,46-len(B)),min(45,len(A)-1)+1):
    a,b = A[l],B[45-l,neg]
    j = np.flatnonzero((a!=0)&(b!=0))
    coefficient += sum(int(x)*int(y) for x,y in zip(a[j],b[j]))
print("exact indexed coefficient N45:",coefficient)

# Independently recover the signed-direction certificate, including the
# minimum number of feasible count vectors over all 243 shifts of this line.
from itertools import combinations
P = next(p for p in combinations(range(1,12),5) if int(Matrix(G[list(p)]).det())%3)
Q = tuple(i for i in range(1,12) if i not in P)
M = Matrix(G[list(P)])
inv = np.array(M.adjugate(),dtype=np.int64)*pow(int(M.det()),-1,9)%9
F9 = G[list(Q)]@inv%9
F = F9%3
u = (324//(3**np.arange(6)))%3
cnt = np.zeros((2,243),dtype=np.int32)
for signidx,sgn in enumerate([1,-1]):
    v = sgn*u%3
    X = np.array(list(product(*(range(int(vj),int(mj)+1,3)
                                for vj,mj in zip(v,m[list(Q)])))),dtype=np.int16)
    for i,h in enumerate(V):
        pivot = (-X@F-3*sgn*h)%9
        length = X.sum(1)+pivot.sum(1)
        cnt[signidx,i]=np.count_nonzero((pivot<=m[list(P)]).all(1)&(length>=37)&(length<=45))
tot = cnt.sum(0)
assert tot.min()>0
print("zero-based pivots/free:",P,Q,"direction:",u.tolist(),
      "shifts covered per sign:",(cnt>0).sum(1).tolist(),
      "joint count vectors per shift [min,max]:",[int(tot.min()),int(tot.max())])

X = np.indices(tuple(map(int,m[list(Q)]+1)),dtype=np.int16).reshape(6,-1).T
Y = (-X@F9)%9
Z = 45-X.sum(1)-Y.sum(1)
ok = (Y<=m[list(P)]).all(1)&(Z>=0)&(Z<=8)
W = np.zeros((int(ok.sum()),12),dtype=np.int16)
W[:,0]=Z[ok]; W[:,list(P)]=Y[ok]; W[:,list(Q)]=X[ok]
assert (W.sum(1)==45).all() and (W@G%9==0).all()
binoms = [[comb(int(v),k) for k in range(int(v)+1)] for v in m]
indexed = sum(prod(b[k] for b,k in zip(binoms,w)) for w in W)
assert indexed==coefficient and indexed>0
print("exact feasible count vectors:",len(W),"sample:",W[0].tolist(),
      "sample indexed contribution:",prod(b[k] for b,k in zip(binoms,W[0])))
```
