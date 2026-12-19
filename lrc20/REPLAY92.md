# Ordered implication replay, December 19

At 06:51:51 EST the full replay exited with status 0 under pipefail. From the NAT campaign directory the project Python interpreter ran

```
nice -n19 "$p" -IBu afternoon_even/chain89.py --replay | cmp - afternoon_even/chain89.json
```

All four stages matched, including coverage90, route97, route82 and route67. The negative controls rejected five altered inputs. The final file matches the chain89 digest in [the evidence index](inputs.json). This verifies the three ordered implication records against the 89 inputs. The old q131 continuation in the saved output belongs to the older route. The B comparison uses only the chain through q67.
