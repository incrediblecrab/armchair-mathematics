```python
import os
import shutil
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path

src = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>

typedef unsigned U;
typedef struct { U a[16], t[16]; } Graph;
typedef struct { int bad, h, arcs, sim; double energy; } Score;
#define B(x) (1u<<(x))
#define PC(x) __builtin_popcount(x)
#define IX(x) __builtin_ctz(x)
static int n;
static U full;
static uint32_t seed;
static U rnd(void) { seed^=seed<<13; seed^=seed>>17; seed^=seed<<5; return seed; }
static int pick(U m) {
    if (!m) return -1;
    int k=rnd()%PC(m);
    while(k--) m&=m-1;
    return IX(m);
}
static void flip(Graph *g,int x,int y) { g->a[x]^=B(y); g->t[y]^=B(x); }
static void reverse(Graph *g) {
    for(int i=0;i<n;i++) { U a=g->a[i]; g->a[i]=g->t[i]; g->t[i]=a; }
}

/* Internal vertices on one shortest bypass of x->y, or 0 if none. */
static U path(const Graph *g,int x,int y,U keep) {
    U layer[16], f=g->a[x]&keep;
    int d=0;
    while(f) {
        U last=f&g->t[y];
        if(last) {
            U end=last&-last, p=end;
            while(d) {
                last=layer[--d]&g->t[IX(end)];
                end=last&-last; p|=end;
            }
            return p;
        }
        layer[d++]=f; keep&=~f;
        U nf=0;
        while(f) { nf|=g->a[IX(f)]; f&=f-1; }
        f=nf&keep;
    }
    return 0;
}

/* Every common neighbor is mandatory. Any remaining separator must hit
   the particular surviving bypass returned by path(). */
static int cut(const Graph *g,int x,int y,U keep,int budget,U protected) {
    U must=g->a[x]&g->t[y]&keep;
    if((must&protected) || PC(must)>budget) return 0;
    budget-=PC(must); keep&=~must;
    U p=path(g,x,y,keep);
    if(!p) return 1;
    if(!budget) return 0;
    for(p&=~protected;p;p&=p-1)
        if(cut(g,x,y,keep&~(p&-p),budget-1,protected)) return 1;
    return 0;
}
static int blocked(const Graph *g,int x,int y,U protected) {
    return cut(g,x,y,full&~(B(x)|B(y)),2,protected);
}
static int degrees(const Graph *g) {
    for(int i=1;i<n;i++) {
        int a=PC(g->a[i]), t=PC(g->t[i]);
        if(a<3||t<3||(a==3&&t==3)) return 0;
    }
    return 1;
}
static int preserves(const Graph *old,const Graph *g) {
    /* The old graph is strong after every <=2 deletions. It suffices,
       and is necessary, to replace every removed arc in the new graph
       after every such deletion avoiding its ends. */
    for(int x=1;x<n;x++)
        for(U m=old->a[x]&~g->a[x];m;m&=m-1)
            if(blocked(g,x,IX(m),0)) return 0;
    return 1;
}
static Score score(const Graph *g) {
    Score s={0};
    U high=0;
    for(int i=1;i<n;i++) if(PC(g->t[i])>3) high|=B(i);
    for(int i=0;i<n;i++) {
        s.arcs+=PC(g->a[i]);
        for(U m=g->a[i]&g->t[i]&((1u<<i)-1);m;m&=m-1) {
            int j=IX(m);
            s.sim+=1+PC(g->a[i]&g->a[j])+PC(g->t[i]&g->t[j]);
        }
        if(i && PC(g->a[i])>3)
            for(U m=g->a[i]&high;m;m&=m-1) {
                s.h++; s.bad+=!blocked(g,i,IX(m),1);
            }
    }
    s.energy=s.bad+.045*s.arcs-.011*s.sim;
    return s;
}
static Graph initial(int overlap) {
    Graph g={0};
    for(int i=1;i<n;i++) {
        for(int j=1;j<n;j++) if(i!=j) flip(&g,i,j);
        if(i<=3) flip(&g,i,0);
        if(i<=overlap || (i>=4 && i<7-overlap)) flip(&g,0,i);
    }
    int order[256],ne=0;
    for(int i=1;i<n;i++) for(int j=1;j<n;j++) if(i!=j) order[ne++]=16*i+j;
    while(ne) {
        int k=rnd()%ne, e=order[k]; order[k]=order[--ne];
        int i=e/16,j=e%16; flip(&g,i,j);
        if(!degrees(&g)||blocked(&g,i,j,0)) flip(&g,i,j);
    }
    return g;
}
static int move(Graph *g) {
    int i=1+rnd()%(n-1), j=1+rnd()%(n-1);
    int typ=rnd()%100;
    if(typ<40) {
        if(i==j) return 0;
        int a=pick(g->a[i]&~g->a[j]&~(1u|B(j)));
        int b=pick(g->a[j]&~g->a[i]&~(1u|B(i)));
        if(a<0||b<0) return 0;
        flip(g,i,a);flip(g,i,b);flip(g,j,a);flip(g,j,b);
    } else if(typ<64) {
        int a=pick(g->a[i]&~1u), b=pick(full&~g->a[i]&~(1u|B(i)));
        if(a<0||b<0) return 0;
        flip(g,i,a);flip(g,i,b);
    } else if(typ<77) {
        if(i==j) return 0;
        flip(g,i,j);
    } else if(typ<94) {
        /* Make N(i)+i contain the augmented row of a tight vertex j.
           A successful move plants a two-vertex sole-crossing side. */
        if(PC(g->a[i])!=4) return 0;
        U possibles=g->t[i]&~1u;
        for(U m=possibles;m;m&=m-1)
            if(PC(g->a[IX(m)])!=3) possibles&=~(m&-m);
        j=pick(possibles); if(j<0) return 0;
        U target=(g->a[j]|B(j))&~B(i);
        U missing=target&~g->a[i];
        if(!missing || (missing&1u)) return 0;
        for(;missing;missing&=missing-1) {
            int b=IX(missing), a=pick(g->a[i]&~(target|1u));
            if(a<0) return 0;
            int z=pick(g->t[b]&~g->t[a]&~(1u|B(a)|B(i)|B(j)));
            if(z<0) return 0;
            flip(g,i,a);flip(g,i,b);flip(g,z,a);flip(g,z,b);
        }
    } else {
        /* Change the augmented matrix's matching along a 4-cycle,
           keeping the prescribed root neighborhoods. */
        if(i==j || !(g->a[i]&B(j)) || !(g->a[j]&B(i))
           || !!(g->a[0]&B(i))!=!!(g->a[0]&B(j))) return 0;
        U diff=(g->t[i]^g->t[j])&~(1u|B(i)|B(j));
        if(!diff) return 0;
        while(diff) { int z=IX(diff); diff&=diff-1; flip(g,z,i); flip(g,z,j); }
    }
    return 1;
}
int main(int argc,char **argv) {
    n=atoi(argv[1])+1; int overlap=atoi(argv[2]);
    full=B(n)-1; seed=0x9e3779b9u+n*47u+overlap;
    Graph best={{0},{0}},g;
    Score bs={.bad=1000},s;
    long long tries=0, feasible=0, accepted=0;
    clock_t start=clock();
    while((double)(clock()-start)/CLOCKS_PER_SEC < 8.5) {
        g=(tries && rnd()%3!=0)?best:initial(overlap);
        s=score(&g);
        if(s.bad<bs.bad || (s.bad==bs.bad && s.energy<bs.energy)) {best=g;bs=s;}
        double hot=.55+.65*(rnd()%1000)/1000.;
        for(int step=0;step<18000;step++) {
            if(bs.bad==0) goto done;
            tries++; Graph v=g;
            int rev=rnd()&1;
            if(rev) reverse(&v);
            if(!move(&v)) continue;
            if(rev) reverse(&v);
            if(!degrees(&v)||!preserves(&g,&v)) continue;
            feasible++; Score ns=score(&v);
            if(ns.bad<bs.bad || (ns.bad==bs.bad && ns.energy<bs.energy)) {
                best=v; bs=ns;
            }
            double temp=.045+hot*(18000-step)/18000.;
            if(ns.energy<=s.energy || (rnd()+.5)/4294967296.<exp((s.energy-ns.energy)/temp)) {
                g=v;s=ns;accepted++;
            }
        }
    }
done:
    printf("%lld %lld %lld %d %d",tries,feasible,accepted,bs.bad,bs.h);
    for(int i=0;i<n;i++) printf(" %u",best.a[i]);
    puts("");
}
"""

def verts(mask):
    return [v for v in range(mask.bit_length()) if mask & (1 << v)]

def inspect(rows, rooted):
    n = len(rows)
    V = range(n)
    bit = [1 << x for x in V]
    full = (1 << n) - 1
    assert all(not row & (bit[x] | ~full) for x, row in enumerate(rows))
    inc = [sum(bit[i] for i in V if rows[i] & bit[j]) for j in V]
    deg = [(i.bit_count(), o.bit_count()) for i, o in zip(inc, rows)]
    assert [i for i in V if deg[i] == (3, 3)] == ([0] if rooted else [])
    ds = [(S, full ^ sum(bit[i] for i in S))
          for k in range(3) for S in combinations(V, k)]
    def flood(a, x, keep):
        seen = front = bit[x]
        while front:
            ns = 0
            while front:
                b = front & -front
                ns |= a[b.bit_length()-1]
                front ^= b
            front = ns & keep & ~seen
            seen |= front
        return seen
    for S, keep in ds:
        x = (keep & -keep).bit_length()-1
        assert flood(rows, x, keep) == flood(inc, x, keep) == keep
    witnesses, bad = {}, []
    heavy = 0
    for x, row in enumerate(rows):
        for y in verts(row):
            h = deg[x][1] > 3 and deg[y][0] > 3
            heavy += h
            if rooted and not h:
                continue
            a = rows.copy()
            a[x] ^= bit[y]
            for S, keep in ds:
                if x in S or y in S or (rooted and 0 in S):
                    continue
                if not flood(a, x, keep) & bit[y]:
                    witnesses[x, y] = S
                    break
            else:
                bad.append((x, y))
    return heavy, bad, witnesses, deg, len(ds)

def splice(a):
    b = len(a)-1
    g = [0]*(2*b)
    for x, row in enumerate(a):
        for y in verts(row):
            if x == 0:
                g[b+y-1] |= 1 << (y-1)
            elif y == 0:
                g[x-1] |= 1 << (b+x-1)
            else:
                g[x-1] |= 1 << (y-1)
                g[b+y-1] |= 1 << (b+x-1)
    return g

with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"s.c").write_text(src)
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        print("No C compiler; native search was not run.")
    else:
        subprocess.run([cc, "-O3", "-std=c99", str(p/"s.c"), "-lm", "-o", str(p/"s")], check=True)
        results = []
        hit = False
        for b in range(11, 16):
            for t in range(4):
                nums = list(map(int, subprocess.check_output(
                    [str(p/"s"), str(b), str(t)], timeout=25).split()))
                tr, fe, ac, miss, nh, *a = nums
                assert len(a) == b+1
                h, bad, _, _, checks = inspect(a, True)
                assert (h, len(bad)) == (nh, miss)
                assert sum(bool(a[i]&1 and a[0]&(1<<i)) for i in range(1,b+1)) == t
                print("b,overlap", (b,t), "proposals,feasible,accepted", (tr,fe,ac),
                      "unblocked/heavy", (miss,h), "intact checks", checks,
                      "H masks", a, "unblocked", bad, flush=True)
                results.append((miss, -h, b, t, a))
                if not miss:
                    hit = True
                    break
            if hit:
                break
        miss, _, b, t, a = min(results)
        g = splice(a)
        h, rem, wit, deg, checks = inspect(g, False)
        print("Best splice: b,overlap", (b,t), "rooted misses", miss,
              "intact checks passed", checks, "arcs", sum(map(int.bit_count,g)),
              "heavy", h, "removable", rem, "critical", len(wit))
        if not rem:
            print("Splice adjacency, indexed from zero:", list(map(verts,g)))
            print("(indegree,outdegree)", deg)
            print("Intact, empty/singleton/pair deletion order:", "1"*checks)
            print("Removed arc = failed ordered pair; blockers:", wit)
```
