```python
import math, shutil, subprocess, tempfile
from pathlib import Path

# Switch the core from {B=3} to H={B>=2}. Each odd B is then a
# one-unit upgrade: 5->7 on H, or 0->3 outside. Ignore all B=0 lights.
prev = Path("/tmp/egz18_front_x85pimz0/front.cpp")
work = Path(tempfile.mkdtemp(prefix="egz18_layers_"))
src = work / "layers.cpp"
src.write_text(prev.read_text().split("void resolve(")[0] + r'''
long long layer[19][2],tested[19],miss[2][3];
void layers(Mask H,int weight,int h){
    Mat base={};
    for(int k=0;k<25;k++)if(H>>k&1)base[k]=5;
    tested[0]++;
    if(robust(base,4))return;
    unordered_set<Mask> open={0};
    for(int l=0;!open.empty();l++){
        layer[l][0]+=open.size();layer[l][1]+=(long long)weight*open.size();
        unordered_set<Mask> next;
        for(Mask Q:open){
            Mat u=base;
            for(Mask t=Q;t;t&=t-1){int k=__builtin_ctz(t);u[k]=u[k]?7:3;}
            int b=2*h+l,used=__builtin_popcount(Q|H);
            if(b==35||(b==34&&!robust(u,2))){
                int j=b-34;
                miss[j][0]++;miss[j][1]+=weight;
                miss[j][2]+=weight*choose(25-used,18-used);
                if(miss[j][0]==1)
                    printf("First unresolved positive core b=%d H=%u Q=%u\n",b,H,Q);
            }
            if(b>=35)continue;
            // Each extension is generated from the predecessor omitting
            // its least bit; any closed predecessor closes the extension.
            Mask add=((1u<<25)-1)&~Q;
            if(used==18)add&=H;
            if(Q)add&=(Q&-Q)-1;
            for(;add;add&=add-1){
                Mask a=add&-add,z=Q|a;
                bool possible=true;
                for(Mask t=Q;t;t&=t-1)if(!open.count(z^(t&-t))){possible=false;break;}
                if(!possible)continue;
                int k=__builtin_ctz(a);Mat v=u;v[k]=v[k]?7:3;
                tested[l+1]++;
                if(!robust(v,4))next.insert(z);
            }
        }
        open.swap(next);
    }
}
int main(int argc,char**argv){
    assert(argc==2);int h=atoi(argv[1]);assert(h>=9&&h<=17);
    init();vector<bool> seen(1u<<25);
    long long orbits=0,labeled=0;
    for(Mask H=(1u<<h)-1;H<(1u<<25);){
        if(!seen[H]){
            int w=0;
            for(const auto&p:perms){Mask z=moveMask(H,p);if(!seen[z]){seen[z]=true;w++;}}
            layers(H,w,h);orbits++;labeled+=w;
        }
        Mask a=H&-H,b=H+a;H=b|(((H^b)/a)>>2);
    }
    assert(labeled==choose(25,h));
    printf("h=%d H-orbits=%lld labeled=%lld Hall tests=%lld\n",h,orbits,labeled,calls);
    for(int l=0;l<=35-2*h;l++)if(tested[l])
        printf(" upgrades=%d tested=%lld open-rep=%lld open-labeled=%lld\n",
               l,tested[l],layer[l][0],layer[l][1]);
    for(int j=0;j<2;j++)
        printf(" b=%d unresolved rep-cores=%lld labeled cores=%lld labeled (support,B)=%lld\n",
               34+j,miss[j][0],miss[j][1],miss[j][2]);
}
''')
exe = work / "layers"
subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                str(src), "-o", str(exe)], check=True)
print("Solver:", work, flush=True)
import time
start = time.monotonic()
for h in (17, 16, 15, 14, 13):
    for b in (34,35):
        q = b-2*h
        print("h,b,labeled (support,B):",h,b,
              math.comb(25,18)*math.comb(18,h)*math.comb(18,q),flush=True)
    try:
        subprocess.run([str(exe),str(h)],check=True,timeout=max(1,270-(time.monotonic()-start)))
    except subprocess.TimeoutExpired:
        print("Time budget reached in h =",h,"; no conclusion for that h.",flush=True)
        break
```
