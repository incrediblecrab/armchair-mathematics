```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

old=r"""
N???WgWW|FZbzW|g^W? N???WgWW|FzbzW|g^W? N??@IGhSkUq[^BnSZs? N??GWddhUINRmiuk^g?
N??G`KwPiqON^`xi^I? N??G`KwPiqTRlEqwyk_ N??G`KwPjSUbqxtY^I? N??G`TTXdLWwmLuU^o?
N??GbMep_{NFmUuY^o? N??GgpbguENbnIvK\w? N??GgpiieS[w\UlYYm? N??GhGwURSO^tYxk^W?
N??GjIcpFSBn]kmsZ[? N??GjTsiliXTtS}_^_? N??GjUiq_wMflUtY^P? N??GjUiqbhuitW}_^_G
N??GpOsTTKw{uYyk]w? N??GphSXdLWwmLuU\[? N??Ha`_B{Nvkvgzo^B? N??Ha`_`{VnbnWvg\w?
N??PALYZCutkr_k[~o? N??PYXwh]LVHuc{o^_? N??XP`F]CNvEuozO]o? N??XP`HSbGPJcihKWw?
N??XPa?_Avlm\kps^CG N??XPa?_Ivlm\kps^CG N??XPbZzVkGwm@pp~?o N??XYdcclINBmWui\i?
N??`QYKTkmNDmSv_][? N??a@SqRIiPtdsmeZk? N??qb?zVR[OFbobp^?o N??qb?zVR[OFbobp~?o
N?@KQdadLIBDISL`~?o N?@dE?NDwpnXnQva^E? N?@dE?NEG~NYnSvc]F? N?@|uoGCGpk^h]pm^E?
N?CGjLwhlqWtuSy_]_G N?CPITkjU[ULsk|O^O? N?CXHOoPYTIW`ZalQZ? N?CXIGhSkUq[zD|I^W?
N?C_?kiRdcysyorY]M? N?Ca?[UYJaTTrIksyi_ N?Ca?[qTBOPvkutY\M? N?Ca?[qTBOQviurY]M?
N?Ca?[qTZRQpicrH}Go N?Ca?kiRCltYrW{[^o? N?CaYhg[CZquiskw^_? N?Ca[WrTRQQpictI|E_
N?ChaTS`|RYp}Cyg]g? N?LR?A?LyvLk_^bo}KG N?LR?ccQCdsjqZb{]M? N?LRC??_Hnj]Z[bk]KG
N?LRCA?_Hnj]Z[bs]KG N?QAjIXi_acTN@NAW@w N?a?GStTRIFRUiYk]W? N?ee@dSY@diiYWbbp}?
N@HI_SSWCTqiwZh{ZM? N@O??KhSSDbpjctg[h_ N@O??p__{JDrTefg[w? N@OWrDc`|TTgshtQ^A?
NBj??CBFW|l{lwuw[Z? NBj@HGcQYTHWcZclQZ? NBjB\jW?ww?^FFwE{Bg NG?GOcSWjITNleuiZi?
NK??AlYVDLtYjWN_XoG NK?GXfALMIJ[iwVEtb_ NK?GXfAT\JFSqoVBtao N?]uf?N{?@aHGbPBp@w
""".split()
sat13=r"""
NhT@G?`TTjTgQqi{Rw? NhT@G@`TTiDgQqisR{? NhT@G@`TTiTgQqisR{?
NhT@G?`WYiUkQpiyRy? NhT@G@TlTYIXQsiwRw? NhT@G@TlPYIWQsiwRw?
NhT@G@TlPYYXQsiwRw? NhT@G@TlTYYXQsiwRw? NhDIO@TjQet[Hodouw?
NHhGg?dtTiBgwpIsZ[? NHhGgBTlOy[XIwuoSw? NhEK_BXmQiUgQpiqC{?
NXJGgBTfQy[ZiyY{ZW? NpUK_Ah\SUlWXoTwDw? NpUK_Ah\SUlWXoTwDw_
NpUK_Ah\SUlWXoTwDwo NpUK_Ah\SUlWXoTwDwO NpUK_Ah\SUlWXpTwDwO
NpUK_Ah\SUlWXpTwDwo NpUK_APiRiPXYoTsDw? NlO[OAXUUITgMqhsK{?
NhMIGBHhTeHYeqmoC{? NhMIGBHhTeHYiqeqC{? NhMIGBHhTeHYioeqC{?
NhMIGBHhTeHYioeoC{? NhMIGBHhTeHYioeoc{? NhELOBXlRYQXQsHwIw?
NhELOBXlRYTWioToiwg NhELOBXlRYTWipToiwg NhEMgAPUYiEkzOQpCy?
NhEMgAPUXj\gcxQqCy? NMjDOAphPyJYLoRwBw? NMjDOAphPyJYLoRwBx?
NMjDOAphPyJYLqRwBx? NMjDOAphPyJYLqRwBw?
""".split()
sat14=r"""
NhEK_AhuUiUgQpHsI{? NhEK_APcTQIgQsQwC{O NhEK_AhuTiHXioHsI{?
NhEK_APuTiH\ioH|Iw? NhEK_APiUqUgQpTsL{? NhEK_AhiUqIiTWlOLw?
NhEK_AhuTiHXHsTwLw? NhEK_APiQiHWQwHoc{_ NhdU?@hhQYUXdwJsTw?
NpUK_BPdRiLYXoToD{? NpUK_BPdRiLYXqToD{? NpUK_BPdRiLYXqTod{?
NpUK_BPdRiLYXoTqd{? NpUK_BPdRiLYXqTqd{? NpUK_BPdRiLYXoTqD{?
NlO[OAXUTYFWhsXwIw? NlO[OAXUTYFWhsXwIx? NlO[OAXpTYIXMsXwIw?
NlO[OAXUUIFXhsXwIw? NlO[OAXUUIIWMqhsK{? NlO[OAheQqIWMohqKy?
NhELOAPiUrUkZOQpCx? NhELOAhiUqUgZO?sI{G NhELOAhi]qUgZO?sI{G
NhELOAhi]qUgZO?vi{G NhELOAhiUqUgZO?vi{G NhELOAhi]qUgZOTsI{G
NhELOBXlRY?WcrQtC{_ NhELOBXlRY?W?~Toiw_ NhELOAPu\jLgcxQqCy?
NhELOAhuTiLg?~Toi{? NhELOAhuTiLg?~Toi{G NhELOAhuTiLg?wToi{?
NhELOAhuTiLgiwToi{G NhELOAhuTiLgcpQqCy? NhELOAhuTiLg?viwi{O
NhELOAhuTiLg?oioi{O NhELOAhuTiLg?oiwi{O NhELOAhuTiLg?wioi{O
NhELOBXlRYTWipToiwg NhELOBXlRYQXQsHwIw? NhELOBXlRY?^ipToiwg
""".split()
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z
def adj(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
def add(a,x):
    return tuple(v|(((x>>i)&1)<<len(a)) for i,v in enumerate(a))+(x,)
def paths(a,k):
    def go(t,free):
        if len(t)==k:
            yield t;return
        i=t[-1]
        for j in bits(a[i]&free):
            yield from go(t+(j,),free&~(a[i]|1<<j))
    for i in range(len(a)):
        yield from go((i,),((1<<len(a))-1)^(1<<i))
def states(a,h,k):
    n=len(a);F=(1<<h)-1
    N=tuple(x|1<<i for i,x in enumerate(a))
    C=list(I.combinations_with_replacement(range(n),k))
    S=[]
    for c in C:
        v=F
        for i in c:v&=~N[i]
        if not v:return None
        S.append(v)
    index={c:i for i,c in enumerate(C)}
    moves=[{index[tuple(sorted(t))] for t in I.product(*(bits(N[i]) for i in c))} for c in C]
    @lru_cache(None)
    def dilate(z):
        if not z:return 0
        b=z&-z
        return (N[b.bit_length()-1]&F)|dilate(z^b)
    while True:
        D=[dilate(z) for z in S];T=[]
        for z,ms in zip(S,moves):
            for m in ms:
                z&=D[m]
                if not z:return None
            T.append(z)
        if T==S:return T
        S=T

buckets=defaultdict(list)
records={}
for tag,rows in (("old",old),("sat13",sat13),("sat14",sat14)):
    for s in rows:
        g=nx.from_graph6_bytes(s.encode())
        if max(dict(g.degree()).values())!=7:
            assert tag=="old"
            continue
        key=tuple(sorted(dict(g.degree()).values()))
        for t in buckets[key]:
            if nx.is_isomorphic(g,records[t][0]):break
        else:
            t=s;buckets[key].append(s);records[t]=g,set()
        records[t][1].add(tag)
print("Degree-seven fold-free order-15 catalog:",len(records),
      "source overlaps",dict(Counter(tuple(sorted(tags)) for _,tags in records.values())),flush=True)
print("Old not recovered by either exhaustive SAT pass:",
      [s for s,(_,tags) in records.items() if tags=={"old"}],flush=True)

def test(s,g):
    h=15;d=7;A=adj(g);B=add(A,0);F=(1<<h)-1
    assert nx.is_connected(g) and next(paths(A,6),None) is None
    assert all(x&~(y|1<<j) for i,x in enumerate(A) for j,y in enumerate(A) if i!=j)
    assert states(A,h,2) is not None
    cap=[d-v.bit_count() for v in A]
    U=sum(1<<i for i,c in enumerate(cap) if c)
    Q=sorted({(1<<i,(1<<j)|(1<<k)|(1<<l)) for i,j,k,l in paths(A,4)})
    while True:
        oldU=U
        for i,t in Q:
            if not U&t:U&=~i
        if U==oldU:break
    c=Counter(cores=1,emptyU=int(not U));M=[]
    # Intersect precomputed forbidden-submask bitsets over all X in parallel.
    nmask=1<<h
    ok=(1<<nmask)-1
    @lru_cache(None)
    def col(i):
        stride=1<<i
        return ((1<<stride)-1)<<stride if 2*stride==nmask else (((1<<nmask)-1)//((1<<(2*stride))-1))*(((1<<stride)-1)<<stride)
    for i in bits(F^U):ok&=~col(i)
    for i in bits(U):
        pass
    from math import comb
    c["afterU"]=sum(comb(U.bit_count(),k) for k in range(1,min(6,U.bit_count())+1))
    for i,t in Q:
        z=col(i.bit_length()-1)
        for j in bits(t):z&=~col(j)
        ok&=~z
    for x in bits(ok&~1):
        if x.bit_count()>6:continue
        c["endpoint"]+=1
        G=add(B,x|1<<h)
        if next(paths(G,6),None) is None:
            c["singleP6free"]+=1
            if states(G,h,2) is not None:M.append(x)
    c["singles"]=len(M);c["hosts"]=int(bool(M))
    if not M:return c
    pairs={}
    for i,j in I.combinations_with_replacement(range(len(M)),2):
        X,Y=M[i],M[j]
        P=add(B,X|1<<h)
        opt=[]
        for e in (0,1):
            G=add(P,Y|1<<h|e<<(h+1))
            if max(v.bit_count() for v in G)<=d and next(paths(G,6),None) is None:opt.append(e)
        pairs[i,j]=opt
    c["pairs"]=sum(bool(es) for es in pairs.values())
    c["forced"]=sum(es==[1] for es in pairs.values())
    def pack(P,sel):
        t=len(sel);c["stage"+str(t)]+=1
        if t==d:
            S=states(P,len(P),3)
            if S is not None:
                gg=nx.Graph();gg.add_nodes_from(range(len(P)))
                gg.add_edges_from((i,j) for i,x in enumerate(P) for j in bits(x) if j<i)
                six=sum(nx.is_isomorphic(gg.subgraph(z),nx.path_graph(6)) for z in I.combinations(gg,6))
                print("CANDIDATE",nx.to_graph6_bytes(gg,header=False).strip().decode(),"P6",six,
                      "openings",len(S),"safe states",sum(z.bit_count() for z in S),flush=True)
            return
        for j in range(sel[-1] if sel else 0,len(M)):
            x=M[j]
            if any(P[i].bit_count()>=d for i in bits(x)):continue
            for es in I.product(*(pairs[i,j] for i in sel)):
                G=add(P,x|1<<h|sum(e<<(h+1+i) for i,e in enumerate(es)))
                if max(v.bit_count() for v in G)<=d and (t<2 or next(paths(G,6),None) is None):
                    pack(G,sel+(j,))
    pack(B,())
    return c

delta=Counter();total=Counter()
for s,(g,tags) in records.items():
    c=test(s,g);total.update(c)
    if "old" not in tags:
        delta.update(c)
        print("additional",s,dict(c),flush=True)
print("Degree-seven fold-free total",dict(total))
print("Increment over turn 9",dict(delta))
prior=Counter(cores=3003,emptyU=457,afterU=13040177,endpoint=11754,singleP6free=5982,
              singles=232,hosts=123,pairs=0,forced=0,stage0=123,stage1=232)
prior.update(delta)
print("Combined ambient (7,15)",dict(prior),flush=True)
```
