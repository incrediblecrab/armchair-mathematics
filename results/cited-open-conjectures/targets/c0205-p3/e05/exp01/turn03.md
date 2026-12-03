```python
import shutil
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path

# Enumerate all choices of diagonal matching and root, not just the
# matching implicit in each seed. Also exhaust single-cell changes,
# single-row/column relocations, and degree-preserving 2-by-2 switches.
seeds = [
    [112,45,163,1031,832,324,304,3592,82,2320,2696,1680],
    [50,1057,387,39,1344,1792,2584,2310,1044,2248,304,712],
    [22,49,2121,197,42,82,780,3328,3744,1328,2688,1154],
    [14,45,97,2179,1824,196,2816,2632,1076,2128,402,1600],
    [112,1037,1539,2307,168,208,1184,100,6784,6160,4110,4928,784],
    [50,37,523,645,3200,530,6272,2320,5192,2092,4418,208,1376],
    [22,529,1289,325,770,3216,5248,2594,4172,26,4192,4768,3136],
    [14,521,27,2051,4864,1220,5408,2316,592,304,6240,656,3202],
    [112,1289,6657,2307,9344,4176,304,9280,106,6150,8324,8836,568,1184],
    [50,21,8715,8229,290,280,7184,4864,1664,2432,14400,5186,704,172],
    [22,325,275,7169,8264,896,10256,4640,8736,1184,8928,5132,2186,336],
    [14,525,8203,12289,2816,1472,5160,8976,178,2192,116,12800,10304,7168],
    [112,4417,777,389,1184,5136,6272,4168,1044,26626,8240,25090,224,19968,270],
    [50,4145,16515,1345,2336,2576,6152,17414,1100,28672,456,8240,8768,6656,8836],
    [22,4117,8211,6657,17472,904,17664,802,228,10280,18496,12296,10368,17424,5184],
    [14,77,16395,8209,12416,1608,8336,9232,22532,3232,16480,4896,2818,16528,1344],
    [112,35841,777,16405,12416,18496,8352,12352,1548,4372,35074,16482,8832,36992,112,17418],
    [50,177,5633,4673,16544,33040,6664,12304,34848,4172,24582,33088,35072,17538,9228,2432],
    [22,32785,153,16405,32778,2818,12576,50176,12384,34828,24704,562,10560,17472,5248,1664],
    [14,261,19,8229,1216,332,8720,41984,50,4560,24704,53760,808,3200,35904,22530]
]

c = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned U;
#define B(i) (1u<<(i))
#define LO(x) ((x)&-(x))
#define IX(x) __builtin_ctz(x)
#define PC(x) __builtin_popcount(x)
static int n,root,rc,mate[16],nh,op,partial;
static U all,M[16],T[16],hr,hc,allowed[16],bad[16];
static U nbr[65536],once[65536],rw[16][16],cw[16][16];
static unsigned char pop[65536];
static long long tried[4],strong[4],matches[4];
static int best[4]={1000,1000,1000,1000},besth[4],bestop[4];
static U rows[4][16];
static clock_t start;

static void match(U left,U freec,int misses,int overlap,int matchedheavy) {
    if(!left) {
        matches[overlap]++;
        int h=nh-matchedheavy;
        if(misses<best[overlap] || (misses==best[overlap] && h>besth[overlap])) {
            best[overlap]=misses; besth[overlap]=h; bestop[overlap]=op;
            int idx[16]; idx[0]=root;
            for(int i=0,k=1;i<n;i++) if(i!=root) idx[k++]=i;
            for(int i=0;i<n;i++) {
                U a=0;
                for(int j=0;j<n;j++)
                    if(i!=j && (M[idx[i]]&B(mate[idx[j]]))) a|=B(j);
                rows[overlap][i]=a;
            }
        }
        return;
    }
    int x=-1,k=17;
    for(U z=left;z;z&=z-1) {
        int i=IX(z),cnt=PC(allowed[i]&freec);
        if(!cnt) return;
        if(cnt<k) {k=cnt;x=i;if(k==1)break;}
    }
    for(U z=allowed[x]&freec;z;z&=z-1) {
        U b=LO(z); mate[x]=IX(b);
        match(left^B(x),freec^b,misses-!!(bad[x]&b),
              overlap+!!((M[x]&B(rc)) && (M[root]&b)),
              matchedheavy+!!((hr&B(x)) && (hc&b)));
    }
}
static void evaluate(void) {
    if(partial) return;
    tried[op]++;
    if(!(tried[op]%32) && (double)(clock()-start)/CLOCKS_PER_SEC>10) {
        partial=1; tried[op]--; return;
    }
    hr=hc=0; memset(T,0,sizeof(T));
    for(int i=0;i<n;i++) {
        if(PC(M[i])<4) return;
        if(PC(M[i])>4) hr|=B(i);
        for(U z=M[i];z;z&=z-1) T[IX(z)]|=B(i);
    }
    for(int j=0;j<n;j++) {
        if(PC(T[j])<4) return;
        if(PC(T[j])>4) hc|=B(j);
    }
    if(PC(hr)+PC(hc)<n-1) return;
    U tightR=all^hr,tightC=all^hc;
    int possible=0;
    for(U z=tightR;z;z&=z-1) if(M[IX(z)]&tightC) possible=1;
    if(!possible) return;
    memset(rw,0,sizeof(rw));memset(cw,0,sizeof(cw));
    /* For a row subset L, N(L) contains its matched columns. Thus
       |N(L)|>=min(n,|L|+3) is exactly strong 3-connectivity.
       Heavy cell ij has a cut iff j occurs once on a tight L through i.
       A root (u,v) avoids the separator iff u in L or v outside N(L):
       v cannot equal the heavy column j. The unions below keep all
       choices witnessing either alternative, not just a single cut. */
    for(U L=1;L<=all;L++) {
        U rest=L&(L-1), a=M[IX(L)],prev=nbr[rest];
        U N=nbr[L]=prev|a;
        U one=once[L]=(once[rest]&~a)|(a&~prev);
        int sz=pop[L],need=sz+3<n?sz+3:n;
        if(pop[N]<need) return;
        U singles=one&hc;
        if(sz>n-3 || !singles || pop[N]!=sz+3) continue;
        for(U z=L&hr;z;z&=z-1) {
            int i=IX(z);
            for(U w=M[i]&singles;w;w&=w-1) {
                int j=IX(w);rw[i][j]|=L;cw[i][j]|=all^N;
            }
        }
    }
    strong[op]++;
    nh=0;
    for(U z=hr;z;z&=z-1) nh+=PC(M[IX(z)]&hc);
    for(U u=tightR;u;u&=u-1) {
        root=IX(u);
        for(U v=M[root]&tightC;v;v&=v-1) {
            rc=IX(v);mate[root]=rc;
            int m=0;
            for(int i=0;i<n;i++) {
                bad[i]=0;allowed[i]=M[i]&((hr&B(i))?all:hc);
                if(hr&B(i)) for(U z=M[i]&hc;z;z&=z-1) {
                    int j=IX(z);
                    if(!(rw[i][j]&B(root)) && !(cw[i][j]&B(rc))) bad[i]|=B(j);
                }
                m+=PC(bad[i]);
            }
            match(all^B(root),all^B(rc),m,0,0);
        }
    }
}
int main(int argc,char **argv) {
    n=argc-1; all=B(n)-1; start=clock();
    for(U z=1;z<=all;z++) pop[z]=1+pop[z&(z-1)];
    for(int i=0;i<n;i++) M[i]=(U)atoi(argv[i+1])|B(i);
    op=0;evaluate();
    op=1;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        M[i]^=B(j);evaluate();M[i]^=B(j);
    }
    op=2;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(M[i]&B(j))
        for(int k=0;k<n;k++) {
            if(!(M[i]&B(k))) {M[i]^=B(j)|B(k);evaluate();M[i]^=B(j)|B(k);}
            if(!(M[k]&B(j))) {M[i]^=B(j);M[k]^=B(j);evaluate();M[i]^=B(j);M[k]^=B(j);}
        }
    op=3;
    for(int i=0;i<n;i++) for(int k=0;k<i;k++)
        for(U p=M[i]&~M[k];p;p&=p-1) for(U q=M[k]&~M[i];q;q&=q-1) {
            U d=LO(p)|LO(q);M[i]^=d;M[k]^=d;evaluate();M[i]^=d;M[k]^=d;
        }
    printf("%d",partial);
    for(int k=0;k<4;k++) printf(" %lld %lld",tried[k],strong[k]);
    puts("");
    for(int k=0;k<4;k++) {
        printf("%d %lld %d %d %d",k,matches[k],best[k],besth[k],bestop[k]);
        for(int i=0;i<n;i++) printf(" %u",rows[k][i]);
        puts("");
    }
}
"""

def exact(a, root):
    n = len(a)
    V = range(n)
    bit = [1 << x for x in V]
    full = (1 << n)-1
    t = [sum(bit[i] for i in V if a[i] & bit[j]) for j in V]
    deg = [(i.bit_count(), o.bit_count()) for i,o in zip(t,a)]
    assert min(min(d) for d in deg) >= 3
    assert [i for i in V if deg[i] == (3,3)] == ([0] if root else [])
    assert not any(a[i] & (bit[i] | ~full) for i in V)
    ds = [(S,full ^ sum(bit[i] for i in S))
          for k in range(3) for S in combinations(V,k)]
    def reach(rows,x,keep):
        s = f = bit[x]
        while f:
            u = 0
            while f:
                b = f & -f
                u |= rows[b.bit_length()-1]
                f ^= b
            f = u & keep & ~s
            s |= f
        return s
    for S,K in ds:
        x = (K & -K).bit_length()-1
        assert reach(a,x,K) == reach(t,x,K) == K
    h, bad, wit = 0, [], {}
    for x in V:
        for y in V:
            if not (a[x]&bit[y]):
                continue
            heavy = deg[x][1]>3 and deg[y][0]>3
            h += heavy
            if root and not heavy:
                continue
            g = a.copy()
            g[x] ^= bit[y]
            for S,K in ds:
                if x not in S and y not in S and not (root and 0 in S):
                    if not reach(g,x,K)&bit[y]:
                        wit[x,y] = S
                        break
            else:
                bad.append((x,y))
    return h,bad,wit,deg,len(ds)

def splice(a):
    b = len(a)-1
    g = [0]*(2*b)
    for x in range(len(a)):
        for y in range(len(a)):
            if not a[x] & (1<<y):
                continue
            if x == 0:
                g[b+y-1] |= 1<<(y-1)
            elif y == 0:
                g[x-1] |= 1<<(b+x-1)
            else:
                g[x-1] |= 1<<(y-1)
                g[b+y-1] |= 1<<(b+x-1)
    return g

with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"m.c").write_text(c)
    subprocess.run([shutil.which("cc") or "gcc","-O3","-std=c99",str(p/"m.c"),
                    "-o",str(p/"m")],check=True)
    records, totals, count = {}, [0]*8, [0]*4
    for s,a in enumerate(seeds):
        lines = subprocess.check_output([str(p/"m"),*map(str,a)],timeout=25).splitlines()
        partial,*stats = map(int,lines[0].split())
        totals = [x+y for x,y in zip(totals,stats)]
        short = []
        for line in lines[1:]:
            t,cnt,miss,h,op,*rows = map(int,line.split())
            count[t] += cnt
            short.append((cnt,miss if cnt else None))
            if cnt:
                key = len(a)-1,t
                record = (miss,-h,rows,s,op)
                if key not in records or record < records[key]:
                    records[key] = record
        print("seed",s,"partial",partial,"matrices tried/strong after necessary filters, by operation",
              stats,"(matchings,best deficit) by overlap",short,flush=True)
        if any(v[0]==0 for v in records.values()):
            break
    print("Totals by operation (identity,toggle,relocation,switch):",totals)
    print("Rooted matchings evaluated by overlap (not distinct isomorphism classes):",count)
    for key,(miss,nh,a,s,op) in sorted(records.items()):
        h,bad,_,_,checks = exact(a,True)
        assert h == -nh and len(bad) == miss
        assert sum(bool(a[i]&1 and a[0]&(1<<i)) for i in range(1,len(a))) == key[1]
        print("verified best",key,"misses/heavy", (miss,h),"source/operation",(s,op),
              "intact checks",checks,"H masks",a,"unblocked",bad)
    miss,_,a,s,op = min(records.values())
    g = splice(a)
    h,bad,wit,deg,checks = exact(g,False)
    print("Best splice: H",a,"degrees",deg,"intact checks",checks,
          "heavy",h,"critical",len(wit),"removable",bad)
    if not bad:
        print("Adjacency:", [[j for j in range(len(g)) if row&(1<<j)] for row in g])
        print("Strength after each size-then-lexicographic deletion:", "1"*checks)
        print("Removed arc = failed ordered pair; blockers:",wit)
```
