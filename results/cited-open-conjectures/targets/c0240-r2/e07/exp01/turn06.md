```python
import base64, lzma, shutil, subprocess, tempfile, time
from pathlib import Path
from itertools import combinations

blob = """
/Td6WFoAAATm1rRGAgAhARwAAAAQz1jM4CW5DQRdAAUJlWjQnbVkmDuDejG0hZ8DAoXxe7mPNvfgRpk+ulVyEVDRI3UzhmOsR6Nd6YV4YExpsYn+G71jVoBS57M4/yK1Aq+ijtk5WAFplfANR1cp5uh/ZWnm1+TtLD3VvknnOPMGg/Oeuz55XKRhBOFCwXVe++KQv51z53lX2uCxif2OHa6JVs2kyXF2d0GC3wAbdN8I9HbUdL4QFSWbvfpCcwCDgYYQQhD7NILUUR2YVxWfoDQMMXu+sJn+OwR94LpvSG7534XXDYIVz254dfZfcnkKDrIbuABizlb56Fsfb/ya+M03ihA/B+u8YMmi3b6fPLs90iUgHfB1j5TowDEOFzdNxR5YbRKNoIDCzrz8pMS7/4PxybgDEBmdhCI0PGAx1LXO/EQOXf+yCWSCRC1rpv9WZH0OZdS7/8LAKi8on8CFPaW71z6cSMIvUJotwEDkCcrkLvSgZauQCNDjfgSVnD/5kvtI3ZGpLkcqPmLnedoqdVYlcTI5ElUZVuwa2O0JhAbvFHdYDyuBX1lkk19QmZIiwkuwm/U22hdAz+qKnDywm2ON/BdX6MdOv42Vk3fD09QItcjaUAaMYcMmUissGwYvImtOofQ10utb1tEXDonKS0mHiQTWUJepqBth+Rxx9bljfZ/wJ/mmzcwFAQV6W/sza5V9NVAlYCGTC7t/kNgUtVS0D/c79D/TZNHNJ9qeimJZPRJGeDZcGItvKEHk5iQJMgePUlMpvMBZFTeHmbdxeUIjRs1nqUasS+MQEVJu3RM7DCrVKEhbYLkf81cgDL3NDW/S2ahVI4snm9FVWpLzNZ+Thgt01Z6CwC5/JhuT6qL4VbszJX29QgXzBd4P2C9W9GSQxIHssrKM/Aur8GjFHjcx+aG02C+tQ/Wjhxzkg6cxsNpIdXvhzc5ulDOPGhCkNHiY+naAMftYAyVOjxYhmhnnKhyiotmq2ppQhJoG88lvSjutXdFD/i3Ye6uHBRSiTYX1pDrLfeqO/gCHtmfJyjbtp9uYW2ebcf3tl9iW/VeKHRGkk999Tl9uHOwIOWkmvTHAOPLg0Vt6HM+0R92JM2Xx3UBVGncatdviW7yR3LcI3kl1Vz4pRUR1y0FC8Bitey5FH/EgHI23HZuQSrj5O3s8+W1Tw51i93voiijBEr7AT08a1B7a8D1NmzidhTemU4UX2Kt3RyzkICa0ElqpXRNrRDs1vnwwqjmgnocSJiYtf1oVHDrgdGyCKJH92NXe1xnyVqmcMgscaVw2JHYOkpOZc0dPOhogc3bK5nrNYAygFsAauaapbkPMqGpt0cBYP5vBskNU4h0FUPguEiik84PUh8ohXObHSJitEewEO1eW4kT8CaUUzTP2AsYsUkoZw1Q7/8CVzq89QO7W2OfSonM+HbUownW/bACGBnUIoP/MSNRH78RLQlkncm8sFe85CBN3oye7avm554airCLYNMGAXZ3vQah3jUMZQOBocToeWXnib5wgSNALd2MvClCqB1IxHiyBiTLnCWoOjqyjwsInUDKNuk1i84W6gKuvBbwrz5VfqMItFvUWRHTa3xgtbO65Z6E826uvk47uCKMd9AKiW0Q07decGPmzqJr9n5JjL7O5w1NMsca7Noi6KcMNTCRYMqxpqcP+2Da6JdSkTsf8HEWTQeeGG+nNlQo229obhShs/HpuMQzz5JZw8rn7glif5f220K+JO8CzCs9v7/dQB8Sw9Z3wzaBCYcvoeemukKnAbvZKpybh2JCTFNG4G97cIK0dJ7UZQqpLjdL3vtf6K3v1QCJk9jHiDeD3fdULp7tkBD92hAfKfJACcpds8TXsCtHMFIruAAmodYRXqVFApI2aq61TaWSjuYCT0AeQlX/4jkIcWMRpbVLCrfH7M8taVad3DPocmrKMqovYpvtBuKMgX7bdlhOiLR4Xf8kYLBJis76qAorqFGbJzt/G0MbkEkPBAVEb2Vi+Ll8oRO95ocWnHaKd4WbWFapl1wsXDp6j38DbFptwFEeijWauMgGWLxidsDkimLjWSk0WkjUzh9+Cu/M95l+Gw++bx84/5UJkdl85GDyVwUypt/0VN3FkEfX8/gD8kntWGWia67mivbcr6XmiPm3QUvrCTW/cae/+S/lViMZvufKP7cOOLZ5X3K1mKhLLjxSDN93DtEqVGlYleQ14TM4TJnCVGIZ7OgLhSIE2kj9W4n/9avCDVpC3oGu3To2VEEILXykKuU1s6eoFXglg3GorY1VEKvsYD9FFYwlfuQ7+OcOTnPuAeH6hHYDcbG+BbpcVH2vs2Hj3FbAzb2Vo/htKqp9l8wUn6/e609Zc4t8xWAgTXZyPR9XcjwEIozISgjCCYDd2XxeFQGtmmMDhzGnk/wXxbuNITLGpnquy9HsR/cDXjJhvu0vgdRzr7bMS4iG3OLjjbemHJp8UVhE9tq3EsbmAfWw6qZXogI/XFqMJFbWPNE/csWkt7Wx/PY5Ghdgisv3tfGf6QvPQKRSDus5ohhbBF/mzj86Cjcy+Hg2Qp0EC7C0ApU9hJTUUxJHrc/4fuffJV1yL/J7wRaJ/eKf/M2/1o7QcM4MZHeWpgtZ5KnrHk1EjhsawOi4FGg+EUq7V+FQDSrOqgOUp023dx2Fuz+bcLaGxgNKkfUeJdmg4jGDXvk5KJTe4n8uVZcj3f+PCrlhyPL3Pw9V2uDyxfYuanOZDSjP1j9rcKP8mcIIxNjDRP5xBm6H5PPCFj0+3ZZnzCPDiS8J/jz7IipiVphFRWv9AHJ5ITr2TpR545ii/SjNZ+DfZC+BzUSiCTiapJqakpqMzZD/GEs/8gREglIB05ioQYJ7RKgm0hH3Mc07P1EXa+FWXHS3dlug0GddsW8nrQoQuiQRl9/LdQyti0bCZ0+TS1CTSNr1EQZjq01NFCpAzYsQYA7UmUrRXLzU5zEarnupVQ6NSYcJSyH6gG7EQN9fOBvD3pBhaQbCcR7iJVkpXbWilBJEmvynfuHLAphHT9fTi7+fn0QhjajLvdXi9Pf7wmPG1yRO/x1digqVWsOBDodcuz9iA2Hb/PRWjPeZspZ/SlYWXaoB7RIyVrLLxbXrzoN3rWSobUv6U06UzVdlbFbnyyHd34rVJ6nSPo27RZBRARZTTNromgbA/sKAa0uVbmc1wgcOF5Wz0MIDDnOMiU/8BSxyw820xFyV7/sbYBsB5og1+wcWUDQ6vFB2dNtZ5LhmQeHBjd/jUWANdlBZNh7sMpiB2l/WGfGkg2belLZv362ecNhdo2OpKqaNDwRRDS0WKtritFbjRE72OVeT6ZPWRlNNa6tARUYRwomnK/gDlj4MW4y75ZikljyZBX2TJRVYsTpic38Wj3pb7VjDKCkHKa9DrZRZRp+elviQSYisIm2KHo+q/zbznWZCOAWu2rdiFkUpJC0T3ADsbzPPVbfqgMSCjXD9GNDR7c+k/EhuSOIRHjNHwlot0nS1s7AH1MOO7qZGj/wTla8iQRNDkgtLjlYlz9EeK69xkXXDZYbd0Wl07hLN2jZTQ6GRIS+/XnjhmsN22Gaq63D1wbVUm71HB/N89MNjh5O5ghZwO6NpRmflpshab6DfAHj8/9uVhZJxDgmIfNMVy2e6/0oUgORVNjNWEJ66rIgHC9Y/P9wHyuMNmrO311MK3gaFtQHcXLZq6D8WR+lfpBPkV+pXrylg3pfxJBwz2wW/myJbTZC8PZuPz9FyvWRZBtAvYsA0035WSZT/Z4TtpQhwnkKuwJGPYXs7XZcm2IA6pgY7X6e7r+DEtogW2IbJzlhJZHs4BOK4BfwiASoovV7og3DQMzg/jRgGlRKpYLVl6ej2fEei7njTKRcc7ZFJN190FsFTOAVq9SaOO++gfFCtU3yo9vIl+SFGUj2ps4MB816Jm5pMBo8PcnO7cxJGSWliBkBwmC/eRWnYrOGdD0qid2URuhbYaz1NGlqsPCTwP76ozSLYUuZmg9XwKReo4OwpVBnRON7R7fcQJhRNS4nc0GJzzXk09WSKJ8MWB2Bu1cv0sPrcOKKxyDPYZfTS1WtRU7cxEYZmtKGLgvcVdKk/woYgfxYsbi2UV/mLpqim63pdaVb3WaHfmrloAHIy/vzhaTPlbKPsDkfcQb2gRZsi+ud2ZnUM6ZKe7vnvs/J106Yc5wsbjXQWwLVcJGokdpVgI3lDDhip7nIe4fOmApW5+QD4B7TQfzHFC5V1EVWAOqGFZXHnczcuV+8Rel/261K1353Wd+zzQltjek2TE6t1TWuxLkFwxLWSOTCrKY68BCbRKz8gJl5NT9o9tKxRiJCwSwsLheYm+kIq26X7SYQcG/n4bRk/ALThe8hBVAIgRImxGzQxhS8Bbv7saSD0aFghyvimUgvXZoCgjWO5ZMVIOYEmd56IwFExopXP6f9/CW8dV2uQceJaeN4ihUvI9AMt8JVq9Maz1DnggWKAA4E0qsgrrLVQ2Iq0dAEOmf3JQ022xAAGgGrpLAADPhhn+scRn+wIAAAAABFla
"""
src = lzma.decompress(base64.b64decode(blob)).decode()
start = time.monotonic()

def rot(x,t,n):
    return ((x<<t)&((1<<n)-1)) | (x>>(n-t))

def kernel(rows,A):
    piv={}
    K=[0]
    for v in rows:
        while v&A:
            k=(v&A).bit_length()
            if k not in piv:
                piv[k]=v
                break
            v ^= piv[k]
        else:
            K += [v^w for w in K]
    return K

def check(B,g,s):
    M=(1<<33)-1
    assert len(g)==B.bit_count()+s and kernel(g,M)==[0]
    for v in g:
        assert kernel(g+[rot(v,11,33)],M)==[0,0]
    D=set()
    for t in range(33):
        K=kernel(g,rot(B,t,33))
        assert len(set(K))==len(K)==1<<s
        D.update(K)
    D.remove(0)
    A={x:{y for y in D if y>x and (x^y) in D} for x in D}
    ne=sum(map(len,A.values()))
    nt=0
    for x in D:
        for y in A[x]:
            C=A[x]&A[y]
            nt+=len(C)
            assert all(not(C&A[z]) for z in C)
    assert (s or not D) and (s!=1 or not ne)
    return len(D),ne,nt

# Compress a b=16 split certificate as repetition words and F4 orbit seeds.
B=8459814784
g=[243388474,2194692619,8027623289,7469508340,7855572816,1292476724,
   7476088183,3765157622,5088931552,2541159613,4627949395,3342507087,
   359548317,6210512981,594855445,7083174029,7281696371,787717832]
U,W=[],[]
i=0
while i<len(g):
    x=g[i]
    if x==rot(x,11,33):
        U.append(x&2047)
        i+=1
    else:
        assert g[i+1] in (rot(x,11,33),rot(x,22,33))
        W.append(x&((1<<22)-1))
        i+=2
g2=[q*(1+(1<<11)+(1<<22)) for q in U]
for w in W:
    x=w|(((w&2047)^(w>>11))<<22)
    g2.extend((x,rot(x,11,33)))
print("Compact certificate B, U, W, (|D|,edges,triangles):",B,U,W,check(B,g2,2),flush=True)

# Independently verify the order-11 *agreement* bound needed for the nonmixed reduction.
def base11(B):
    P=[i for i in range(11) if B>>i&1]
    b=len(P)
    edge=[rot(B,t,11) for t in range(11)]
    at=[[t for t in range(11) if edge[t]>>i&1] for i in range(11)]
    col=[0]*11
    for j,i in enumerate(P):
        col[i]=1<<j
    if not b:
        return []
    def span(xs):
        a=[0]
        for x in xs:
            a += [v^x for v in a]
        return frozenset(a)
    F=[span(col[i] for i in P if e>>i&1) for e in edge]
    allv=set(range(1,1<<b))
    def dfs(free,F):
        if not free:
            return True
        def dom(i):
            return allv.difference(*(F[t] for t in at[i]))
        i,V=min(((i,dom(i)) for i in free),key=lambda p:(len(p[1]),p[0]))
        for x in sorted(V):
            col[i]=x
            FF=F.copy()
            for t in at[i]:
                FF[t]=F[t]|{v^x for v in F[t]}
            if dfs(free-{i},FF):
                return True
        return False
    if dfs(set(range(11))-set(P),F):
        return [sum((v>>j&1)<<i for i,v in enumerate(col)) for j in range(b)]
    return None

covered=set()
basis11=[]
for b in range(6):
    for pp in combinations(range(11),b):
        B=sum(1<<j for j in pp)
        if B in covered:
            continue
        gg=base11(B)
        if gg is None:
            print("No simultaneous basis at 11 for mask",B,flush=True)
            continue
        assert all(kernel(gg,rot(B,t,11))==[0] for t in range(11))
        dual=[x for x in range(2048) if all((x&v).bit_count()%2==0 for v in gg)]
        assert len(dual)==1<<(11-b)
        assert all(not any(x and not(x&rot(2047^B,t,11)) for x in dual) for t in range(11))
        orb={sum(1<<((a*i+t)%11) for i in pp) for a in range(1,11) for t in range(11)}
        covered |= orb | {v^2047 for v in orb}
        basis11.append((B,gg))
print("Order-11 masks with verified simultaneous basis, incl duals:",len(covered),"/ 2048",
      "representatives and generators:",basis11,flush=True)

# Use the same deterministic driver and generator recipe for every reported size.
# Counts at the other sizes are completed results from runs 4 and 5.
prev=[
    [73536,0,33225,2374,2624,22764],
    [184812,18084,76357,598,737,5492],
    [233615,602,0,20710,49727,224976],
    [517739,0,0,21864,62200,258400],
    [0,0,0,62395,224435,945779],
    [0,0,0,81090,319293,1163539],
    [0,0,0,59472,276673,1424514],
    [0,0,0,69954,365584,1325121],
    [0,0,1527609,1295,5418,29600],
    [0,1094641,66292,2474,9423,59779],
    [517739,147737,188177,201,873,5476],
    [233615,269708,9671,460,2376,13800],
]
rows={10+i:v for i,v in enumerate(prev)}
half=[0,0,0,0,24,192,1152,5164,18528,54336,134523,286080,529630,860203,1232609,1563922,1760659]
# At b=3 the only mixed shape is (double,single). Normalize their distinct
# Z/11 coordinates to (0,1). Missing and selected Z/3 labels are equal or distinct.
half[3]=2
expected=half+half[::-1]
assert len(expected)==34
with tempfile.TemporaryDirectory(prefix="mixed33-") as tmp:
    path=Path(tmp)
    (path/"driver.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-DNDEBUG",
                    str(path/"driver.cpp"),"-o",str(path/"driver")],check=True)
    for b in [22,23,*range(24,31),*range(3,10)]:
        N=expected[b]
        sec=int(255-(time.monotonic()-start))
        assert sec>2
        res=subprocess.run([str(path/"driver"),str(b),"0",str(N+1),str(sec),"33"],
                           check=True,text=True,capture_output=True,timeout=sec+10)
        for line in res.stdout.splitlines():
            tag,*nums=line.split()
            nums=list(map(int,nums))
            if tag=="EX":
                B,kind,n,e,t,*g=nums
                assert check(B,g,kind%3)==(n,e,t)
            elif tag=="RESULT":
                bb,skip,n,complete,*rest=nums
                assert (bb,skip,n,complete)==(b,0,N,1) and sum(rest[:7])==N
                print("b, N, cyclic[0:3], split[0:3], misses, digest:",b,N,*rest,flush=True)
                rows[b]=rest[:6]
            else:
                print(line,flush=True)
for b in range(3,31):
    assert sum(rows[b])==expected[b],(b,rows[b])
agg=[sum(r[i] for r in rows.values()) for i in range(6)]
print("Mixed b=4..23:",sum(expected[4:24]),"; all mixed:",sum(expected),
      "; totals cyclic[0:3], split[0:3]:",agg,
      "; combined by s:",[agg[i]+agg[i+3] for i in range(3)],flush=True)
```
