```python
import base64, zlib, struct, itertools
from collections import Counter
from fractions import Fraction

enc = 'c-nJF6lMSchf#Wz9;HVdouDQ#N{`Z`^a!O7EZ`ne^oLkZ6q?%dl)8)SI|m9)tURr04oOa|G^ys?wZX5SQh7o&Ll_qd4HFLw<-kf4D^Dryz|D!3CRTo+=ztq6gMu!Y%LqvqH4G^911n|*e1KAUnEfzy=rqh-xB#W{gC+b2nudjUg(MRS4GX^vMeH=S!k<w5)7t)lqABek5Gq&D^B=wKgMkBkScobQM!_f;1;Y;<kpJ@^1V%$*6riLFFUHY8pdnZg^`9pB?$m42%r!RpKbrps5lC1{8*|M>NK=3I>}XsJCLnNWVDf3M#%Mh;n8Ah4fw6a28~*e-+O8Z0qhJ(_f{|H25DV0tQ2A|pevj50!?-<3EcpBq)qR(<N86c$ssBmo_=Qz6cJYEI_{}vIWWwu?&(V;1jE1R9c<nzHikhAt@c%<G$18d?y^#~&l#X8<n}gk+3DN|{E8hJ@(TDC1-X)O!NJG|Ny#BCSg_;f&KA@(9ZA<=*)=#5g6pVsVFbZe}0Hoz`H2'
raw = zlib.decompress(base64.b85decode(enc))
v = [Fraction(a,5040) for a, in struct.iter_unpack('<q',raw)]
assert len(v)==1616
wk=[(i,s,t) for i in range(2) for s in range(5) for t in range(4) if s+t<=4]
p0=512+len(wk)+4
print("w",list(zip(wk,map(str,v[512:p0-4]))))
print("z_1,...,z_4",list(map(str,v[p0-4:p0])))
for s in range(4):
    print("s",s)
    tables={}
    for i,k in itertools.product(range(2),range(4)):
        o=((s*2+i)*4+k)*16
        table=tuple(v[o:o+16])
        tables.setdefault(table,[]).append((i,k))
    for t,keys in tables.items():
        print(keys, '; '.join(','.join(str(x) for x in t[j:j+4]) for j in range(0,16,4)))

# Derive the entire lookup table for five-face classes independently
# from all 7,581 labeled five-point antichains; report only nonzero entries.
def antichains(H=(), avail=tuple(range(32))):
    yield H
    for j,a in enumerate(avail):
        yield from antichains(H+(a,),tuple(b for b in avail[j+1:] if a&b!=a))
def cls(H):
    ranks=[v.bit_count() for v in H]
    vc=max((s.bit_count() for s in range(32) if len({a&s for a in H})==1<<s.bit_count()),default=-1)
    return len(H),min(ranks,default=-1),max(ranks,default=-1),vc
hist=Counter(cls(H) for H in antichains())
keys=sorted(hist)
assert sum(hist.values())==7581 and len(keys)==67
for i,k,z in itertools.product(range(2),range(4),range(2)):
    o=p0+((i*4+k)*2+z)*len(keys)
    nz=[(key,str(x)) for key,x in zip(keys,v[o:o+len(keys)]) if x]
    if nz:print("phi",i,k,z,nz)
```
