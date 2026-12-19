```python
from itertools import combinations, combinations_with_replacement
from math import comb
import numpy as np

# Test the four finite supports themselves. The first eight vertices are
# the old four-set and its four private witnesses. Each following integer
# is the adjacency mask to ALL preceding vertices, not just to the seed.
supports = [
(7,31,[18,30,803,300,2609,3891,10805,56,2617,28732,150081,524111,751960,752473,748634,8276581,4946793,33518958,41577073,133955700,193690746,326863489,402650502,326863497,1475344788,398437526,2550135966,31465376417,31507609511,136230991278,241994561972,547071196097,960998929870,515924819154,2170564902102,8758973168353,17280196934629,17283485269478,70368738672106,87681757213164,267697250368754]),
(31,63,[15,286,799,1839,3895,7995,15676,24387,57159,15688,32603,393053,916830,1605483,1425261,7208302,16678771,33554293,67108214,67119480,133037436,452882307,452882315,469761430,2684288919,8585215901,14965259678,30597431205,30601641895,94485069741,257698037166,511637880755,9126779316,1404991176629,1520955276726,3262564515767,16492674170296,11905649319356,70362838106051,52225189216199,140737481834441,281474971860941,1125899905662414,70334919243986,2040689822695379,6754676271218645,15762573462863318,33354784733691865,65161454958968282,141300438035971548,286048428060604385,288010369136230371,864690886322159589,1441151803986017766,4323314732982108137,8935000923213430250,18158513697557708268,286048428060604145,73654753399293901298,147573882504936928500,295147905178941788408]),
(63,31,[26,30,31,1825,1577,1837,1839,52,30519,91963,196924,524111,1048407,1046618,2096219,6274909,16775015,12554600,33417067,100661614,268433267,536346740,1006536569,1610573443,1324251015,8053029262,14226978703,10200512147,12347996310,31675350683,274340978589,459024578469,1096827233963,2189862834604,1640004286894,8754753402803,17590306996408,35183667122620,70347269341123,70368744161229,208898619341262,70096000121042,1125876016086995,2251226435530709,3940649606840281,8444180566112474,12947848928688604,35527937008568289,35957856708589539,144115183780887014,288230376051023849,540431955246709226,35527937008044017,2305843009213169650,4611686014132288500,9223372036854758392]),
(63,63,[30,287,813,1839,3895,7995,8764,32583,62285,122703,261975,376410,384859,1487452,2093917,8388455,16118633,16252526,66977651,134214517,267910774,75772536,536853116,2147483535,4026531478,4293779355,12884900765,30064751525,30056378022,128848887723,240383947693,446676598446,1099511562163,2147451060,2199023254457,6597069766330,15083925119676,35145650143171,70368742077132,140737486255053,175908967448274,281474974612437,844351647252182,2251799813551065,4503599625269980,8759841291793377,8970949730759653,27021529044745958,63050394782007018,58476426411635436,288230376151710705,574666334290607346,1152886322382209268,2305843005262954744])]
E=tuple(combinations(range(4),2))
def bits(m):
    while m:
        z=m&-m;yield z.bit_length()-1;m-=z
def build(b,f,tail):
    ms=[sum(1<<j for k,(j,i) in enumerate(E) if i==v and b>>k&1) for v in range(4)]
    ms += [(1<<v)|sum(1<<(4+j) for k,(j,i) in enumerate(E) if i==v and f>>k&1) for v in range(4)]
    A=[]
    for i,m in enumerate(ms+tail):
        assert 0<=m<1<<i
        for j in bits(m):A[j]|=1<<i
        A.append(m)
    return A
def pathcount(A,k):
    full=(1<<len(A))-1
    def dfs(v,z,d):
        t=A[v]&z
        if d==1:return t.bit_count()
        return sum(dfs(w,z&~(A[v]|(1<<v)),d-1) for w in bits(t))
    ordered=sum(dfs(v,full^(1<<v),k-1) for v in range(len(A)))
    assert not ordered%2
    return ordered//2
def hole(A,z):
    for k in (4,5,6):
        def go(p,avail):
            v=p[-1]
            for w in bits(A[v]&avail):
                if len(p)==k-1:
                    if A[w]>>p[0]&1:return p+(w,)
                elif len(p)==1 or not A[w]>>p[0]&1:
                    ans=go(p+(w,),avail&~(1<<w)&~(A[v] if len(p)>1 else 0))
                    if ans:return ans
        for v in bits(z):
            ans=go((v,),z&~(1<<v))
            if ans:
                assert all(bool(A[ans[i]]>>ans[j]&1)==(j-i in (1,k-1))
                           for i,j in combinations(range(k),2))
                return ans
    return None

pc=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def game(A,k):
    n=len(A); words=(n+63)//64;full=(1<<n)-1
    N=[m|(1<<i) for i,m in enumerate(A)]
    def packed(m):return [(m>>(64*j))&((1<<64)-1) for j in range(words)]
    safe=np.array([packed(full^m) for m in N],dtype='<u8')
    T=np.empty((n,)*k+(words,),dtype='<u8')
    T[...] = np.array(packed(full),dtype='<u8')
    for axis in range(k):
        shape=[1]*k+[words];shape[axis]=n
        T &= safe.reshape(shape)
    block=(n+7)//8; tab=np.zeros((block,256,words),dtype='<u8')
    for j in range(block):
        for m in range(1,256):
            lo=m&-m;i=8*j+lo.bit_length()-1
            tab[j,m]=tab[j,m^lo] | np.array(packed(N[i] if i<n else 0),dtype='<u8')
    inds=np.array(list(combinations_with_replacement(range(n),k)),dtype=int).T
    assert inds.shape[1]==comb(n+k-1,k)
    moves=[np.array(list(bits(m)),dtype=int) for m in N]
    hist=[];first=None
    while True:
        S=T[tuple(inds)]
        zero=np.flatnonzero(~S.any(axis=-1))
        hist.append((int(pc[S.view(np.uint8)].sum()),len(zero)))
        if first is None and len(zero):
            first=(len(hist)-1,tuple(map(int,inds[:,zero[0]])))
        if not S.any():break
        byte=T.view(np.uint8)
        reach=np.zeros_like(T)
        for j in range(block):reach|=tab[j,byte[...,j]]
        # Intersect over the Cartesian product of the cops' closed
        # neighborhoods, one axis at a time; no cop move is omitted.
        for axis in range(k):
            source=np.moveaxis(reach,axis,0)
            target=np.empty_like(source)
            for i,adj in enumerate(moves):
                target[i]=np.bitwise_and.reduce(source[adj],axis=0)
            reach=np.moveaxis(target,0,axis)
        U=T&reach
        if np.array_equal(T,U):break
        T=U
    return hist,first
for n,c in [(4,2),(5,2)]:
    A=[(1<<((i-1)%n))|(1<<((i+1)%n)) for i in range(n)]
    assert game(A,c-1)[1] is None and game(A,c)[1] is not None
for b,f,tail in supports:
    A=build(b,f,tail);n=len(A);full=(1<<n)-1
    # In the five-star, s=0 and the leaves are 1,2,3,4. Leaf 4
    # misses the other three, hence is a maximum complement-degree root.
    assert A[0]&30==30 and A[4]&14==0
    assert all(m&15 for m in A[4:])
    print("b f n edges P5s P6s",b,f,n,sum(m.bit_count() for m in A)//2,
          pathcount(A,5),pathcount(A,6),flush=True)
    print("residual holes outside N[0,j], j=1,2,3,4:",
          [hole(A,full&~(A[0]|A[j]|1|(1<<j))) for j in (1,2,3,4)],flush=True)
    copnumber=None
    for k in (1,2,3):
        hist,first=game(A,k)
        if first is not None and copnumber is None:copnumber=k
        print("k",k,"(remaining states,empty openings) by round",hist,
              "first winning (round,opening)",first,flush=True)
    print("exact cop number:",copnumber if copnumber is not None else ">=4",flush=True)
```
