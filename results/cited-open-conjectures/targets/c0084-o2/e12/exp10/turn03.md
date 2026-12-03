```python
from pathlib import Path
from tempfile import TemporaryDirectory, gettempdir
from hashlib import sha256
from subprocess import run
from time import monotonic

digest = "ef4e35e76fe25237"
path = Path(gettempdir()) / ("lookup_runs_" + digest) / "band.cpp"
data = path.read_bytes()
assert sha256(data).hexdigest().startswith(digest)
src = data.decode()

def replace_once(old, new):
    global src
    assert src.count(old) == 1
    src = src.replace(old, new)

# With j=1 the two seam braids expose bb, so the displayed top loses two
# letters. Include those elements separately, using their actual length.
replace_once("const int N=length(top.v);", """
 const int N=length(top.v);
 assert(N == 2*(abc[0]+abc[1]+abc[2])+2-2*(abc[1]==1));
 assert(!(active&2) || abc[1]>=2);
""")
replace_once("Results counts{},redcounts{};", """
Results counts{},redcounts{};
long long strata[2][8]{};
""")
replace_once("++regions[active];", """
   ++strata[abc[1]>1][active];
   if(active==7){
     cout<<"Fully variable orthant i,j,k >= "<<abc[0]<<","<<abc[1]<<","<<abc[2]
         <<" respectively; corank: vertices/positives/qualifying zeros"<<endl;
     for(int h=8;h<=H;++h)
       cout<<h<<": "<<r[h].v<<"/"<<r[h].p<<"/"<<r[h].qual<<endl;
   }
   ++regions[active];
""")
replace_once("else solve({1,lo,1},7);", """
 else {
   solve({1,1,1},5);
   solve({1,2,1},7);
 }
 for(int z=0;z<2;++z){
   cout<<(z?"j>=2 reduced":"j=1 normalized")<<" regions by mask:";
   for(long long v:strata[z])cout<<" "<<v;
   cout<<endl;
 }
""")

with TemporaryDirectory(prefix="lookup_h12_") as tmp:
    cpp, exe = Path(tmp)/"band.cpp", Path(tmp)/"band"
    cpp.write_text(src)
    run(["g++", "-std=c++17", "-O3", str(cpp), "-o", str(exe)], check=True)
    start = monotonic()
    run([str(exe), "12"], check=True, timeout=275)
    print("Completed joint corank 0–12 decision in %.2fs" % (monotonic()-start))
```
