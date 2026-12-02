```python
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

# Independent of the Mordell-Weil seeds: exhaust reduced X=(p/v)^2 by
# denominator, with no bound on p. For each v,d intersect the lists of
# p obtained by factoring (w-p)(w+p)=d*i*v^2, 1<=i<=11.
source = r'''
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#define LIMIT 262144
#define SIZE 32768
typedef uint64_t U;
static int spf[LIMIT+1], ds[31], nd, stamp[SIZE], serial;
static unsigned char repeated[SIZE];
static U keys[SIZE];
static int ndiv[331], divs[331][40], comp[331][40];

static inline void record(U p, int d, int v, int *used) {
    unsigned h = (unsigned)((p * UINT64_C(11400714819323198485)) >> 49);
    while (stamp[h]==serial && keys[h]!=p) h=(h+1)&(SIZE-1);
    if (stamp[h]!=serial) {
        assert(++*used < SIZE);
        stamp[h]=serial; keys[h]=p; repeated[h]=0;
    } else if (!repeated[h]) {
        repeated[h]=1;
        printf("A %d %d %" PRIu64 "\n",d,v,p);
    }
}
int main(void) {
    for (int j=2;j<=LIMIT;j++) if (!spf[j]) {
        for (int k=j;k<=LIMIT;k+=j) if (!spf[k]) spf[k]=j;
    }
    for (int d=1;d<=30;d++) {
        int ok=1;
        for (int j=2;j*j<=d;j++) if (d%(j*j)==0) ok=0;
        if (ok) ds[nd++]=d;
    }
    for (int c=1;c<=330;c++) for (int j=1;j<=c;j++) if (c%j==0) {
        int k=ndiv[c]++;
        assert(k<40);
        divs[c][k]=j; comp[c][k]=c/j;
    }

    struct timespec begin,now;
    timespec_get(&begin,TIME_UTC);
    for (int v=1;v<=LIMIT;v++) {
        int prime[12],nf=0;
        U blk[12];
        for (int a=v;a>1;) {
            int p=spf[a];
            U pp=1;
            do {a/=p;pp*=p;} while (a%p==0);
            prime[nf]=p;
            if (p==2) pp/=2;
            blk[nf++]=pp*pp;
        }
        for (int di=0;di<nd;di++) {
            int d=ds[di],used=0;
            ++serial;
            for (int i=1;i<=11;i++) {
                int c=d*i, odd=0;
                if (v&1) {
                    if (c&1) odd=1;
                    else if (c%4==0) c/=4;
                    else continue;
                } else if (v%4==2 && (c&1)) {
                    // n/4 odd would force p even, contrary to gcd(p,v)=1.
                    continue;
                }
                // Factor n when odd and n/4 when even. In the latter
                // case use (w-p)/2 and (w+p)/2; their difference is p.
                // Each prime dividing v must go entirely to one side.
                U unit[128]={1};
                int len=1;
                for (int k=0;k<nf;k++) {
                    int l=prime[k];
                    U b=blk[k];
                    while (c%l==0) {b*=l; c/=l;}
                    assert(b>1 && 2*len<=128);
                    for (int z=0;z<len;z++) unit[len+z]=unit[z]*b;
                    len*=2;
                }
                // Remaining factors are coprime to v and split freely.
                for (int z=0;z<len;z++) {
                    U left=unit[z],right=unit[len-1-z];
                    for (int t=0;t<ndiv[c];t++) {
                        U u=left*divs[c][t],w=right*comp[c][t];
                        if (u<w) record((w-u)>>odd,d,v,&used);
                    }
                }
            }
        }
        if (v%1024==0) {
            timespec_get(&now,TIME_UTC);
            if (now.tv_sec-begin.tv_sec>=195 || v==LIMIT) {
                printf("END %d\n",v);
                return 0;
            }
        }
    }
    return 1;
}
'''
with TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/"pairs.c").write_text(source)
    run(["gcc", "-O3", "-std=c11", str(path/"pairs.c"), "-o", str(path/"pairs")],
        check=True)
    lines = run([str(path/"pairs")], capture_output=True, text=True,
                check=True, timeout=220).stdout.splitlines()
assert lines[-1].startswith("END ")
limit = int(lines.pop().split()[1])
anchors = []
for line in lines:
    tag,d,v,p = line.split()
    assert tag=="A"
    anchors.append(tuple(map(int,(d,v,p))))
assert len(anchors)==len(set(anchors))

def sq(n):
    return n>=0 and isqrt(n)**2==n

first_by_bin = Counter()
joined_by_bin = Counter()
hist = Counter()
all_windows = set()
all_curves = set()
new_joins = []
maxv = 0
for d,v,p in anchors:
    assert gcd(p,v)==1
    a,q = p*p,d*v*v
    near = [j for j in range(1,12) if sq(a+j*q)]
    assert len(near)>=2
    for t,K in enumerate(near):
        all_curves.update((d,i,K) for i in near[:t])
    k = near[1]
    b = 128 if v<=128 else 1<<(v-1).bit_length()
    first_by_bin[b]+=1
    hits = [j for j in range(k-69,70) if sq(a+j*q)]
    pos = [j for j in hits if a+j*q>0]
    starts = set()
    for e,f,g in zip(pos,pos[1:],pos[2:]):
        if e and g-e<=13:
            starts.update(range(max(k,g)-69,min(0,e)+1))
    if not starts: continue
    joined_by_bin[b]+=1
    m = max(sum(s<=j<s+70 for j in hits) for s in starts)
    hist[m]+=1
    maxv=max(maxv,v)
    all_windows.update((q,a+s*q) for s in starts)
    if v>128: new_joins.append((d,v,p,m))
assert first_by_bin[128]==429 and joined_by_bin[128]==158
wh = Counter()
top = []
for q,a in sorted(all_windows):
    m=sum(sq(a+j*q) for j in range(70))
    wh[m]+=1
    if m>=13: top.append((m,q,a))
print("Exhaustive denominator bound (no numerator cutoff):",limit)
print("Distinct first anchors, distinct first curves, joined anchors, largest joined denominator:",
      len(anchors),len(all_curves),sum(hist.values()),maxv)
print("By denominator bin upper endpoint (first, joined), final bin truncated at bound:",
      [(b,first_by_bin[b],joined_by_bin[b]) for b in sorted(first_by_bin)])
print("Joined anchors by best containing-window score:",sorted(hist.items()))
print("Joins beyond v=128 (d,v,p,maximum):",new_joins[:40],"total",len(new_joins))
print("Distinct (q,a) windows by exact Q:",sorted(wh.items()))
print("Ties and wins (Q,q,a):",top)
for m,q,a in top:
    if m>=14:
        print("Winning certificate (N,q,a,index/root pairs):",70,q,a,
              [(j,isqrt(a+j*q)) for j in range(70) if sq(a+j*q)])
```
