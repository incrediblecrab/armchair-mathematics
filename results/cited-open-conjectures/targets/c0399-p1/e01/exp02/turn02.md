REPORT: No counterexample on the 256 tested lines. Every one of the 3,917 generic open intervals gave exactly **54 red and 36 blue mutations** over ten black-then-white rounds. The labeled state returned after ten rounds on every interval.

| Sweep direction | Lines | Generic intervals | Intervals tied throughout | Tied endpoints |
|---|---:|---:|---:|---:|
| \(e_{a_1}-e_{a_5}\) | 128 | 1,706 | 0 | 1,578 |
| \(e_c-e_{a_3}\) | 128 | 2,211 | 2 | 2,085 |

The sweep split each line at exact rational zeros of the comparison gaps and independently replayed an interior point of every generic interval using integer arithmetic. It found **2,355 distinct strict mutation patterns**. Individual rounds ranged from 1 to 9 reds, but the ten-round total never varied.

For an exact replay, in coordinate order \((a_1,a_2,a_3,a_4,a_5,c,u,v,w)\), take \((1849,-506,1740,-866,-1573,550,1042,1414,1524)\). Its red counts are \((5,5,7,5,5,5,5,7,5,5)\); the smallest absolute comparison gap is \(274\), and its first state return is at round 10.

These slices are ruled out as a source of counterexamples. The evidence supports the prediction for this bigraph but does not cover its whole fan.
