```python
from itertools import combinations
from collections import Counter
import ctypes as C
import subprocess
import tempfile
from pathlib import Path

# Rebuild from scratch: the previous run's directory need not persist.
# Also, in the 15-regular branch vertex 0 itself can be the anchor.
src = r"""
#include <stdint.h>
#include <string.h>
typedef uint32_t U;
#define BIT(i) (1u<<(i))
#define PC(x) __builtin_popcount(x)
static int mx(int a,int b){return a>b?a:b;}
static int mn(int a,int b){return a<b?a:b;}
static void edge(U *x,int i,int j){x[i]|=BIT(j);x[j]|=BIT(i);}

/* On increasing spans, I[e,o] is the maximum number of edges in a
   traversal beginning with oriented edge e, assuming e itself red.
   The descending-span pass computes the corresponding prefix length.
   Inner and outer extensions use disjoint vertices apart from e. */
static int paths(int n,U *r,U *b,int full){
    int I[28][28][2],row[28]={0},col[28]={0},changed=0;
    for(int h=1;h<n;h++)for(int i=0,j=h;j<n;i++,j++){
        int a=1+col[j],z=1+row[i];
        I[i][j][0]=a; I[i][j][1]=z;
        if(r[i]&BIT(j)){
            if(mx(a,z)>=8)return -1;
            row[i]=mx(row[i],a);col[j]=mx(col[j],z);
        }
    }
    if(!full)return 0;
    memset(row,0,sizeof(row));memset(col,0,sizeof(col));
    for(int h=n-1;h>=1;h--)for(int i=0,j=h;j<n;i++,j++){
        int a=1+row[i],z=1+col[j];
        if(!(b[i]&BIT(j)) &&
           mx(a+I[i][j][0],z+I[i][j][1])-1>=8){
            if(r[i]&BIT(j))return -1;
            edge(b,i,j);changed=1;
        }
        if(r[i]&BIT(j)){
            row[i]=mx(row[i],z);col[j]=mx(col[j],a);
        }
    }
    return changed;
}
int pathcheck(int n,U *r,U *b){return paths(n,r,b,1);}

/* Each type is 2*linear_gap+side. side=0 permits S-neighbors in
   the prefix before w in the circular order after v, side=1 the suffix.
   Outsiders in equal gaps are listed in their actual linear order. */
int test(const char *w,int t,int m,const int *ty,int full){
    int d=strlen(w),n=d+1+m,id[28],pos[16],cut[12],p=0;
    U r[28]={0},b[28]={0},univ=BIT(n)-1;
    for(int g=0;g<=d+1;g++){
        for(int z=0;z<m;z++)if(ty[z]/2==g){
            id[p++]=-2-z;cut[z]=(g<=d-t?t+g:g-(d-t+1));
        }
        if(g<=d){
            int h=g<d-t?t+g:(g==d-t?-1:g-(d-t+1));
            if(h>=0)pos[h]=p;
            id[p++]=h;
        }
    }
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        int x=mn(id[i],id[j]),y=mx(id[i],id[j]);
        if(x>=0){
            if(w[x]!='A'||w[y]!='B')edge(r,i,j);
        }else if(x==-1)edge(b,i,j);
        else if(y==-1)edge(r,i,j);
        else if(y>=0){
            int z=-2-x;
            if((y<cut[z])==(ty[z]&1))edge(r,i,j);
        }
    }
    if(!full)return paths(n,r,b,0)>=0;
    for(;;){
        int changed=paths(n,r,b,1);
        if(changed<0)return 0;
        /* A rank-B vertex needs an earlier blue rank-A predecessor. */
        for(int j=0;j<d;j++)if(w[j]=='B'){
            U cand=0;
            for(int i=0;i<j;i++)
                if(w[i]=='A' && !(r[pos[j]]&BIT(pos[i])))cand|=BIT(pos[i]);
            if(!cand)return 0;
            if(!(cand&(cand-1)) && !(b[pos[j]]&cand)){
                edge(b,pos[j],__builtin_ctz(cand));changed=1;
            }
        }
        /* For each diagonal i,j, all common blue neighbors must be
           on one side. This forbids the perimeter, not the chords. */
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            U common=b[i]&b[j];if(!common)continue;
            U inside=BIT(j)-BIT(i+1);
            U outside=univ&~(inside|BIT(i)|BIT(j));
            if((common&inside)&&(common&outside))return 0;
            U side=(common&inside)?outside:inside;
            U u=b[i]&side&~r[j],z=b[j]&side&~r[i];
            if(u||z)changed=1;
            while(u){int k=__builtin_ctz(u);u&=u-1;edge(r,j,k);}
            while(z){int k=__builtin_ctz(z);z&=z-1;edge(r,i,k);}
        }
        int sum=(28-n)*d;
        for(int i=0;i<n;i++){
            if((r[i]&b[i])||PC(b[i])>d)return 0;
            sum+=mn(d,27-PC(r[i]));
        }
        if(sum<420)return 0;
        if(!changed)return 1;
    }
}
"""
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/"x.c").write_text(src)
    subprocess.run(["cc","-O3","-shared","-fPIC",str(path/"x.c"),"-o",str(path/"x.so")],
                   check=True)
    lib=C.CDLL(str(path/"x.so"))
    lib.test.argtypes=[C.c_char_p,C.c_int,C.c_int,C.POINTER(C.c_int),C.c_int]
    lib.pathcheck.argtypes=[C.c_int,C.POINTER(C.c_uint32),C.POINTER(C.c_uint32)]
    def test(w,t,ty=(),full=True):
        return bool(lib.test(w,t,len(ty),(C.c_int*len(ty))(*ty),full))

    # Verify not just existence but every inferred blue edge against
    # a literal single-edge-flip oracle on small partial colorings.
    import random
    rng=random.Random(92047)
    for it in range(120):
        n=rng.randrange(9,14)
        es=list(combinations(range(n),2))
        idx={e:i for i,e in enumerate(es)}
        patterns=[]
        for q in combinations(range(n),9):
            for a in (q,q[::-1]):
                p=[a[k] for k in (0,8,1,7,2,6,3,5,4)]
                patterns.append(sum(1<<idx[tuple(sorted(e))] for e in zip(p,p[1:])))
        rm=sum(1<<i for i in range(len(es)) if rng.random()<0.45)
        if it%3==0:
            s=rng.choice(patterns)
            rm|=s^(s&-s)
        r=(C.c_uint32*n)();b=(C.c_uint32*n)()
        for k,(i,j) in enumerate(es):
            if rm>>k&1:r[i]|=1<<j;r[j]|=1<<i
        ret=lib.pathcheck(n,r,b)
        holes=[s&~rm for s in patterns]
        assert (ret<0)==(0 in holes)
        if ret>=0:
            want={x.bit_length()-1 for x in holes if x and not x&(x-1)}
            got={k for k,(i,j) in enumerate(es) if b[i]>>j&1}
            assert got==want
    print("Both-orientation edge-forcing oracle checks passed.",flush=True)

    for na,nb,expected in [(8,8,209),(8,7,374),(7,8,374)]:
        d=na+nb;m=27-d
        census=Counter()
        type_hist=Counter()
        caps_hist=Counter()
        for aa in combinations(range(d),na):
            w=bytearray(b"B"*d)
            for x in aa:w[x]=65
            w=bytes(w)
            avail=matched=0
            for x in w:
                if x==65:avail+=1
                elif avail:avail-=1;matched+=1
            if matched!=d-8:continue
            census["words"]+=1
            for t in range(d+1):
                if not test(w,t,full=False):continue
                census["forced-red survivors"]+=1
                if d==15 and t!=d:continue
                census["after regular endpoint reduction"]+=1
                if not test(w,t):continue
                census["root closure survivors"]+=1
                types=[u for u in range(2*(d+2)) if test(w,t,[u])]
                type_hist[len(types)]+=1
                cap={}
                for u in types:
                    k=2
                    while k<=m and test(w,t,[u]*k):k+=1
                    cap[u]=k-1
                caps_hist.update(cap.values())
                if sum(cap.values())<m:
                    census["insufficient total multiplicity"]+=1
                    continue
                # These are pairwise necessary conditions, not a proof of
                # extendibility. Test both orders within the same gap.
                incompatible=[]
                for u,z in combinations(types,2):
                    if not test(w,t,[u,z]) and (u//2!=z//2 or not test(w,t,[z,u])):
                        incompatible.append((u,z))
                census["distinct type pairs tested"]+=len(types)*(len(types)-1)//2
                census["incompatible distinct type pairs"]+=len(incompatible)
                # Is there a compatible set whose type capacities sum to m?
                # Simple exact weighted clique decision, with an ordered
                # branching bound. Omitting other constraints is intentional.
                bad={u:set() for u in types}
                for u,z in incompatible:bad[u].add(z);bad[z].add(u)
                def fits(left,need):
                    if need<=0:return True
                    budget=sum(cap[x] for x in left)
                    while left and budget>=need:
                        x=left[0];left=left[1:]
                        if fits([y for y in left if y not in bad[x]],need-cap[x]):
                            return True
                        budget-=cap[x]
                    return False
                if fits(sorted(types,key=lambda u:-cap[u]),m):
                    census["survive pair compatibility and caps"]+=1
        assert census["words"]==1430 and census["forced-red survivors"]==expected
        print("split",na,nb,"census",dict(census),flush=True)
        print("viable single-type count per branch:",dict(sorted(type_hist.items())),flush=True)
        print("multiplicity upper bound per type:",dict(sorted(caps_hist.items())),flush=True)
```
