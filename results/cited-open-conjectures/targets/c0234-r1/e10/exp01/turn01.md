```python
import math
import os
import shutil
import subprocess
import tempfile

src = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>

typedef uint32_t U;
#define N 23
#define LIM (1u << N)
#define MASK (LIM-1u)

static U next_subset(U x) {
    U lo=x&-x, y=x+lo;
    return y | (((x^y)>>2)/lo);
}
static U prefix(U x) {
    x=(x>>12)|((x<<11)&MASK);
    x^=x<<1; x^=x<<2; x^=x<<4; x^=x<<8; x^=x<<16;
    return x;
}
static U compressed[1<<20];

int main(void) {
    for (int a=1;a<=7;a+=2) for (int b=a;b<=23-a-b;b+=2) {
        int nc=0, found=0;
        uint64_t count[25]={0};
        for (U s=(1u<<b)-1;s<(1u<<(23-a));s=next_subset(s))
            compressed[nc++]=s;

        for (U A=(1u<<a)-1;A<LIM;A=next_subset(A)) {
            U rot=A;
            int canonical=1;
            for (int r=1;r<N;r++) {
                rot=((rot<<1)&MASK)|(rot>>22);
                if (rot<A) {canonical=0; break;}
            }
            if (!canonical) continue;
            U bits[24]={0}, dep[3][256];
            int t=0;
            for (int j=0;j<N;j++) if (!(A&(1u<<j))) bits[t++]=1u<<j;
            for (int p=0;p<3;p++) {
                dep[p][0]=0;
                for (unsigned j=1;j<256;j++)
                    dep[p][j]=dep[p][j&(j-1)]|bits[8*p+__builtin_ctz(j)];
            }
            for (int i=0;i<nc;i++) {
                U s=compressed[i];
                U B=dep[0][s&255]|dep[1][(s>>8)&255]|dep[2][s>>16];
                /* Positions in these masks are in physical order 0,2,4,... mod 23.
                   v has labels 1 on A, 2 on B, 3 elsewhere.
                   P,Q are the coefficient planes of v^2. */
                U P=A|B, Q=MASK^A, PQ=MASK^B;
                U f=P,g=Q;  /* planes of v*u, initially u=v */
                int d=1;
                for (;d<N;d++) {
                    U x=prefix(f), y=prefix(g);
                    if ((x|y)&(1u<<22)) break;
                    x<<=1; y<<=1; /* exclusive prefixes: w[0]=0 */
                    f=(P&x)^(Q&y);
                    g=(Q&x)^(PQ&y);
                }
                count[d]++;
                if (d==N && !found) {
                    printf("W %d %d %d ",a,b,N-a-b);
                    for (int k=0;k<N;k++) {
                        U bit=1u<<((12*k)%N);
                        putchar((A&bit)?'1':(B&bit)?'2':'3');
                    }
                    puts(""); fflush(stdout); found=1;
                }
            }
        }
        for (int d=N-1;d>=1;d--) count[d]+=count[d+1];
        printf("C %d %d %d",a,b,N-a-b);
        for (int d=1;d<=N;d++) printf(" %" PRIu64,count[d]);
        puts(""); fflush(stdout);
    }
    return 0;
}
"""

F = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
inv = (0,1,3,2)

def certify(digits):
    v = list(map(int, digits))
    n = len(v)
    def apply(u):
        w = [F[inv[x]][y] for x,y in zip(v,u)]
        return [F[inv[v[i]]][w[i-1]^w[(i+1)%n]] for i in range(n)]
    u = v[:]
    assert apply(u) == [0]*n
    for _ in range(1,n):
        w = [None]*n
        w[0] = 0
        for j in range(0,2*n,2):
            t = (j+1)%n
            k = (j+2)%n
            val = w[j%n] ^ F[v[t]][u[t]]
            assert w[k] is None or w[k] == val
            w[k] = val
        new = [F[x][y] for x,y in zip(v,w)]
        assert apply(new) == u
        u = new

    e = [F[x][v[(i+1)%n]] for i,x in enumerate(v)]
    def path(edges):
        prev, cur = [1], [0,1]
        for x in edges:
            nxt = [0]+cur
            for j,c in enumerate(prev):
                nxt[j] ^= F[x][c]
            prev,cur = cur,nxt
        return cur
    poly = path(e[:-1])
    for j,c in enumerate(path(e[1:-2])):
        poly[j] ^= F[e[-1]][c]
    assert poly == [0]*n+[1]

    h = [1]
    for x in e[:-1]:
        h.append(inv[F[x][h[-1]]])
    seam = F[e[-1]][h[-1]]
    tail = [F[x][inv[seam] if i%2==0 else seam] for i,x in enumerate(h)]
    l,r = [0]*43,[0]*43
    vertices = []
    for j,x in enumerate(h+tail):
        side = j%2
        new,other = (l,r) if side==0 else (r,l)
        new[0] ^= x
        for i in range(2,43):
            rhs = F[r[0]][l[i-2]] if i%4 in (2,3) else F[l[0]][r[i-2]]
            new[i] = rhs ^ other[i]
            if i==2 and side==0:
                l[1] = l[2]
        vertices.append((side,tuple(new)))
    assert not any(l+r)
    residuals = []
    for j,(side,x) in enumerate(vertices):
        s,y = vertices[(j+1)%46]
        assert s!=side and vertices[j]!=vertices[j-2]
        L,R = (x,y) if side==0 else (y,x)
        assert L[1]==L[2] and R[1]==0
        for i in range(2,43):
            rhs = F[R[0]][L[i-2]] if i%4 in (2,3) else F[L[0]][R[i-2]]
            residuals.append(L[i]^R[i]^rhs)
    assert not any(residuals) and len(set(vertices))==46
    fmt = lambda seq: ''.join(map(str,seq))
    print("CERT v", digits, "e", fmt(e), "h", fmt(h), "tail", fmt(tail),
          "seam", seam, "chain", n, "P=x^23", "distinct", len(set(vertices)),
          "zero_residuals", residuals.count(0), "both_endpoints_zero", flush=True)

cc = next((p for x in ("cc","gcc","clang") if (p:=shutil.which(x))), None)
if cc is None:
    print("No C compiler; use NumPy census next turn.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td,"census")
        subprocess.run([cc,"-O3","-std=c99","-x","c","-","-o",exe],
                       input=src,text=True,check=True)
        normalized, labeled = [0]*23,[0]*23
        first = True
        print("a b c | counts reaching lengths 1,3,5,...,23; "
              "lengths 2j and 2j+1 checked equal", flush=True)
        with subprocess.Popen([exe],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                tag,a,b,c,*data = line.split()
                a,b,c = map(int,(a,b,c))
                if tag=="W":
                    if first:
                        certify(data[0])
                        first=False
                    continue
                ds = list(map(int,data))
                assert tag=="C" and len(ds)==23
                assert ds[0]==math.comb(23,a)//23*math.comb(23-a,b)
                assert ds[1::2]==ds[2::2] and ds[0]==ds[1]
                orders = 6 if len({a,b,c})==3 else 3
                for j,val in enumerate(ds):
                    normalized[j]+=val
                    labeled[j]+=23*orders*val
                print(a,b,c,"|",*ds[::2],flush=True)
            assert proc.wait()==0
        assert labeled[0]==(3**23-3)//4
        print("NORMALIZED TOTAL", *normalized[::2])
        print("LABELED TOTAL (after parity filter)", *labeled[::2])
```
