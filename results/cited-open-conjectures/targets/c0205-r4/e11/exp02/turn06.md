```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, permutations
from operator import or_
from time import monotonic
import base64, hashlib, zlib
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=monotonic()
data=r"""c-lQxEpy{Y5Z#n~C1o#Fk)za>fWSCX83_mq7)(~GMFN6?^8*&_Pneus-T(uG009GmzytRa1P|^{+Sjj@MbACc>W|m`#@2c_C)p?OtzGu@jWO1`(?q<uED-E3C2;|YU$wyI2Zz8%=C!ZdAc}qJW<irKKx@69tB&8r?*q<lI=dskchx!2_=>4}3t}d|27X26P2Yn}WbXQEq3z3GL1gc?4{qLwZI?RKI_l7S9Lz&#j3-Kd57c;5C~kt*;tR3uE8-N9H-XeI<?o)BR>}k(qs>P8`g)7FpK*T+8@SwVA}jgt5FHVJ+#@P7{ddnaV;0M4pO>*5Ux4`G7ognFNk_coiq)v-!YSU^ztYccjuHRv;-0oXvahIb8$}-JTA+DYi1q<IZp9B5TkS7P3<tF0rAstnm+(6M`%!rwA9<hr|ET<jso;zIl7ax~A84h2o(Jwtv42mcFH<!cZ7fE-Hq5k1#xck>#}U?s^fU)Udd36KgGKOG_%uEu?<R@^*%vK4>5R;=&pQ)?$+_wH-5d_YV?NODII6un4fM0)cOyj4&6()Nvuuk8uf#T=_}%kK(KlBk14q9*209Hp89e&lk^ilGlH<59bBSjcMK7rQ=IpN+axHAg*=I53nsCzld?+}d5g4rthdeL;xPt!qRKz-ug8TVg@A(~&_b>JSM)!NqI4{GVb<9o4IV?TV_G3vN+^FXetlnQr@(#hW@8B10(`1#-qXZfZq^+Q145Y1$L4vWXBz-V<>gUcC_8)#rrMlyQiL(F3{H(nOKCo^x9#&acAsqVwgX?2A5$Ux)A{{o0l@8p;(2aZ+LpK(Eif)K#*GhkA&yt>ft@NxY=|uO~6DvFw<6vd4pc9EN`>bWwKP8^Qp1_PvHJ)i>Ul<qrqGQY_sZ(^$bGxsf*&mP#bef*Y15kC5H9D8FQ63JB)NAIB=Vm@P{4TyK`m6eze;eh$YL$NoLieJD?j^rGOo2SC(EnB*0KBgh%*TU8|K0TMLqH!7jn1#?I8Qt@v@dhVz0S*?^^c0drR-Tp)%L7IP>9Ss+>5@te%%B0Pv3j)L$&n!?n0nOg{tpvIH*4IKf>kyVlW>9rk!Mt^^Td-Ix?sFdvdCm!l_;gr#dekd6`>BUV!r5V>;p-@A7;Uf1Dqk?)}-3|M9%WUom}i%pXql6XgE_@J8pW_raC*ATaYAJT&_5-~adxuTt|}"""
raw=zlib.decompress(base64.b85decode(data))
assert hashlib.sha256(raw).hexdigest()=='4e2827583eb7ad5bfdf743fa861a22415917c145d69141c33abb406b5bf67f41'
forests=[int.from_bytes(raw[i:i+8],'little') for i in range(0,len(raw),8)]
def bits(m):
    m=int(m)
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

ALL=32767
pc=np.array([i.bit_count() for i in range(32768)],dtype=np.int16)
a=np.arange(256)
sub=(a[:,None]>>np.arange(8))&1
states=[(u,b) for u in range(256) for b in range(128)
        if not u&b and (127&~(u|b)).bit_count()<=2]
sid=np.full((256,128),-1,dtype=np.int16)
base=np.empty((len(states),256),dtype=np.int16)
fl=np.empty_like(base)
for s,(u,b) in enumerate(states):
    sid[u,b]=s
    n=np.where((b>>np.arange(7))&1,pc[a&~u,None],pc[a,None])-sub[:,:7]
    base[s]=np.minimum(n,3).sum(1)
    fl[s]=(n>=3)@(1<<np.arange(7))

pairs=list(combinations(range(7),2))
lights=[tuple(zip(p,q)) for p in pairs for qq in pairs for q in permutations(qq)]
UALL=(1<<len(lights))-1
def ints(tab):
    return [int.from_bytes(t,'little') for t in np.packbits(tab,axis=1,bitorder='little')]
ids=[[pairs.index(tuple(sorted(e[k] for e in l))) for l in lights] for k in (0,1)]
@lru_cache(None)
def tables(t,k):
    sl=base-(sub@np.array(t))
    valid=np.flatnonzero(sl.min(1)>=0)
    arr=np.zeros((len(states),21),dtype=bool)
    for h,(i,j) in enumerate(pairs):
        arr[valid,h]=(pc[fl[valid]&((1<<i)|(1<<j))]<=sl[valid]).all(1)
    return ints(arr[:,ids[k]])
lighttab=np.array(lights)
clean=[]
for p in range(128):
    crossing=(((p>>lighttab[None,:,:,0])&1) &
              ((np.arange(128)[:,None,None]>>lighttab[None,:,:,1])&1)).any(2)
    clean.append(ints(~crossing))

cuts=[]
dels=[sum(1<<i for i in s) for n in range(3) for s in combinations(range(15),n)]
vv=np.arange(32768,dtype=np.int32)
for S in dels[16:]:
    x=vv[((vv&S)==0)&(pc[vv]>=2)&(pc[vv]<=11)]
    cuts.append(np.stack([x,ALL^(x|S)]))
X,Y=np.concatenate(cuts,axis=1)
del cuts
xh=X&255; yh=(Y>>8)|(Y&128)
qs=sid[xh,Y&127]; ps=sid[yh,X>>8]
order=np.argsort(xh*256+yh,kind='stable')
X,Y,qs,ps=X[order],Y[order],qs[order],ps[order]
ptr=np.searchsorted((xh*256+yh)[order],np.arange(65537))
del order,xh,yh

def groups(E):
    return [(k,v,[i for i,e in enumerate(E) if e[k]==v])
            for k in (0,1) for v in range(8)]
def pack(E,lo,hi):
    gs=groups(E)
    while all(a<=b for a,b in zip(lo,hi)):
        moved=False
        for k,v,g in gs:
            if len(g)<2: continue
            mn=[lo[i] if k else 13-hi[i] for i in g]
            room=10+len(g)-sum(mn)
            if room<0:return False
            for i,m in zip(g,mn):
                if k and m+room<hi[i]:hi[i]=m+room; moved=True
                if not k and 13-m-room>lo[i]:lo[i]=13-m-room; moved=True
        if not moved:return True
    return False

def sieve(E):
    row=np.zeros((8,256),dtype=np.int16)
    for e,(i,j) in enumerate(E):row[i]+=(32+e)*sub[:,j]
    cross=np.zeros((256,256),dtype=np.int16)
    for i in range(8):
        b=1<<i; cross[b:2*b]=cross[:b]+row[i]
    tq,tp=[tuple(4-sum(x[k]==v for x in E) for v in range(8)) for k in (0,1)]
    Q,P=tables(tq,1),tables(tp,0)
    ds=[]; masks=[]
    for e in range(len(E)):
        bins=np.flatnonzero(cross.ravel()==32+e)
        ix=np.concatenate([np.arange(ptr[i],ptr[i+1]) for i in bins])
        ms=[Q[q]&P[p]&clean[i][j] for q,p,i,j in zip(qs[ix],ps[ix],X[ix]>>8,Y[ix]&127)]
        take=np.fromiter((bool(m) for m in ms),bool,count=len(ms))
        ds.append(ix[take]);masks.append([m for m in ms if m])
    assert all(map(len,ds))
    lo=[int(pc[X[d]].min()) for d in ds];hi=[int(pc[X[d]].max()) for d in ds]
    assert pack(E,lo,hi)
    for e,d in enumerate(ds):
        take=(pc[X[d]]>=lo[e])&(pc[X[d]]<=hi[e])
        ds[e]=d[take]
        masks[e]=[m for m,b in zip(masks[e],take) if b]
    links=[]
    for k,v,g in groups(E):
        if len(g)<2: continue
        shore=X if k else Y
        for e,f in combinations(g,2):
            h,ii=np.unique(shore[ds[e]],return_inverse=True)
            j,jj=np.unique(shore[ds[f]],return_inverse=True)
            mixed=(h[:,None]|j)
            n=pc[mixed>>8] if k else pc[mixed&127]
            ok=((h[:,None]&j)==0)&(n<=7-(v<7)-(4-len(g)))
            u,w=np.nonzero(ok)
            links.append((e,f,ii.tolist(),jj.tolist(),len(h),len(j),u.tolist(),w.tolist()))
    while True:
        common=UALL
        for m in masks:common &= reduce(or_,m,0)
        if not common:return 0,None,None
        moved=False
        for e,f,ii,jj,na,nb,u,w in links:
            A=[0]*na;B=[0]*nb
            for i,m in zip(ii,masks[e]):A[i]|=m&common
            for j,m in zip(jj,masks[f]):B[j]|=m&common
            sa=[0]*na;sb=[0]*nb
            for i,j in zip(u,w):
                sa[i]|=B[j];sb[j]|=A[i]
            for a,idx,sup in ((e,ii,sa),(f,jj,sb)):
                old=masks[a];new=[m&sup[i] for m,i in zip(old,idx)]
                if new!=old:
                    masks[a]=new;moved=True
                    if not any(new):return 0,None,None
        if not moved:return common,ds,masks

def reach(D,i,live):
    seen=fr=1<<i
    while fr:
        z=0
        for u in bits(fr):z|=D[u]
        fr=z&live&~seen;seen|=fr
    return seen

def sat(E,L,ds,masks,li,budget):
    H=[(i,7 if j==7 else 8+j) for i,j in E]
    F=set(H)|{(8+i,j) for i,j in L}
    pool=IDPool(); cnf=[]
    A={(i,j):pool.id(('a',i,j)) for i in range(15) for j in range(15) if i!=j
       and ((i<=7 and j<7) or (i>=8 and j>=7))}
    for k in (0,1):
        for v in range(15):
            d=(4 if (v<=7 if not k else v>=7) else 3)-sum(e[k]==v for e in F)
            lits=[z for e,z in A.items() if e[k]==v]
            cnf.extend(CardEnc.equals(lits,d,vpool=pool,encoding=EncType.seqcounter).clauses)
    rv=[[pool.id() for v in range(15)] for e in E]
    cv=[[pool.id() for v in range(15)] for e in E]
    for k,v,g in groups(E):
        side=rv if k else cv
        for e,f in combinations(g,2):
            for i in range(15):cnf.append([-side[e][i],-side[f][i]])
    for e in range(len(E)):
        sels=[]
        for d,m in zip(ds[e],masks[e]):
            if not (m>>li)&1:continue
            s=pool.id();sels.append(s)
            cnf.extend([[-s,rv[e][i]] for i in bits(X[d])])
            cnf.extend([[-s,cv[e][i]] for i in bits(Y[d])])
        cnf.append(sels)
        cnf.extend([[-rv[e][i],-cv[e][j],-z] for (i,j),z in A.items()])
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        while True:
            solver.conf_budget(budget)
            res=solver.solve_limited()
            if res is None:return 'budget'
            if not res:return 'unsat'
            model=set(solver.get_model())
            arcs=F|{ij for ij,z in A.items() if z in model}
            D=[sum(1<<j for i,j in arcs if i==u) for u in range(15)]
            added=0
            for S in dels:
                live=ALL^S
                for i in bits(live):
                    x=reach(D,i,live)
                    if x==live:continue
                    y=live^x
                    assert not any((x>>u)&(y>>v)&1 for u,v in F)
                    solver.add_clause([z for (u,v),z in A.items() if (x>>u)&(y>>v)&1])
                    added+=1;break
            if added:continue
            assert len(dels)==121 and len(arcs)==53
            assert all(not(D[i].bit_count()==sum(v==i for u,v in arcs)==3) for i in range(15))
            cert=[]
            for i,j in sorted(arcs):
                T=D[:];T[i]^=1<<j
                for S in dels[16:]:
                    if S&((1<<i)|(1<<j)):continue
                    x=reach(T,i,ALL^S);y=ALL^(x|S)
                    if y>>j&1:
                        assert sum((D[u]&y).bit_count() for u in bits(x))==1
                        cert.append((i,j,S,x,y));break
                else:raise AssertionError((i,j))
            print("COUNTEREXAMPLE row masks",D,"witnesses i,j,S,X,Y",cert,flush=True)
            return 'certified'

stat=Counter(); remaining=[]; results=Counter()
for t,F in enumerate(forests):
    if monotonic()-start>242:
        remaining.extend((i,-1) for i in range(t,len(forests)))
        break
    E=tuple(divmod(b,8) for b in bits(F))
    common,ds,m=sieve(E)
    stat[common.bit_count()]+=1
    if common:
        if common.bit_count()<=40:
            for li in bits(common):
                res=sat(E,lights[li],ds,m,li,3000)
                results[res]+=1
                if res=='budget':remaining.append((t,li))
                if res=='certified':raise SystemExit
        else:remaining.extend((t,li) for li in bits(common))
    if (t+1)%25==0:
        print("forests processed",t+1,"placement survival histogram",dict(stat),
              "SAT",dict(results),"seconds",round(monotonic()-start,1),flush=True)
print("histogram #compatible labeled light matchings per forest",dict(sorted(stat.items())),
      "joint SAT",dict(results),"unresolved",len(remaining),"seconds",round(monotonic()-start,1))
buf=b''.join(i.to_bytes(1,'little')+(j+1).to_bytes(2,'little') for i,j in remaining)
print("unresolved (forest index u8, light index+1 u16 LE, 0=all), b85 zlib",
      base64.b85encode(zlib.compress(buf,9)).decode() if len(zlib.compress(buf,9))<14000 else "too long")
```
